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
Import Parameters.
Import QT QDd Qod QcLU QaF Qao Qbo Qah Q0f QKH Qqh QsF QQ Qac Qai QcLV Qaq QJ QbD QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiC8 input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At(Ix&Fits)Enter Body Fl.
split;[exact(Yi3k input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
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
+exact(Yi4c en z ev Fe Fits(Yi4b input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yis(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4e input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3e en z ex C Body).
Qed.
End QcNq.
Module QcNr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb0 QT Qp6 QkX Q2M QJo QbW QaF Qao Qb9 QzK Qpx QQ QbM Qjy Qai QcLV Qaq QJ QbD Qab Qaj QcNq Qly QY QN QG QAR QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiC9 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P) ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(Ydw(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
refine(YiC8 input ctxt s0 k lower a u e e ev rec YgC _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6m input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX YgC _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcNr.
Module QcNs.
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
Import QOl QaD QZ QT QU QCb Qcl Qao QaU Qkg Qte QsF QQ Qbd Qac Qbm QcLV Qaq QJ Qab Qbu QCf Qbk QN Qau Qc2 QiF Qae Qak QcN Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem warm_address_above {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeWs en fin hp r addr(n2w 1)rv(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiCA {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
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
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4W(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma YiCB {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yi5 x ev ->Yi5 z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(Yi4c x z ev Fe Fits).
exact(YiCA root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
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
Import Parameters.
Import QZ QT Qaa Qao QaU QKH Qqh QcLV QJ QbD QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YiCC root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.
Lemma YiCD root(e o:S)ev rec site f args:YH ev ->YiCC root e o ev rec site f args ->YcR root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
exact(conj Iz(Yi4c x z ev Fe Fits High)).
Qed.
Lemma YiCE root(e o:S)ev rec site f args:YH ev ->YiCC root e o ev rec site f args ->YcR root e(Yi3i o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Slot)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
split;[exact Iz|rewrite<-Slot;unfold Yl;apply High].
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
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
Import finite_map alist.
Import QcLM Qbc QT QU Qod QaF Qao QbFB Qbo Qah QcLN Qkg Qte QsF QQ QbM Qbd Qac Qai Qaq QJ QY Q3H QaK QN Qb9o Qkl QG Qak QcNt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiCF input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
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
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTo en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4C x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfYM input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
intros addr Bnd;apply High;lia.
Qed.
Lemma YiCG input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiCC(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi4H input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCF input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yqe o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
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
Import QcNu QVy QuQ QyV Qb0 QT Qp6 QkX QJo QbW QaF Qaa Qao Qb9 QzK Qbo Qfo Qsr Qpx QQ QbM Qjy QY4 QP4 Qai QcLV Qaf Qaq QJ QbD Qab Qaj QcNq QY QN QG QIU Qhv Qar Qad QKH Qqh QZ QcNt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCH(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->YiCC(before_mark Yb5(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiCG input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiCI input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->YcR(before_mark Yb5(Yh f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply YiCD;[exact Fe|].
exact(YiCH e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.
Lemma YiCJ input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(before_mark Yb5(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
refine(YiC8 input ctxt s0 k lower a u e e ev rec Yb5 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiCK(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(before_mark Yb5(Yh f0))e(Yi3i o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yl z0 ev 112=Yl x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(Yi3j input ctxt s0 k lower a u e o ev rec Yb5 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcNv.
Module QcNw.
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
Import QT Qod QaF Qao Qbo Qah QRL QsF QQ Qac QSp Qai QcLV Qaq QJ QbD QY QN Qkl QG Qak QcNs QcNt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiCL input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))) ->YiCC(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yg9n input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(YiCA _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma YiCM input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiCD;[exact Fe|].
exact(YiCL input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma YiCN input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x))) ->YiCC(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi42 input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YKd input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yis(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiCO input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiCD;[exact Fe|].
exact(YiCN input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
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
Import Qblu QbYZ QyV QZ QT Qao Qb9 Qbo QVd QDc QsY QbO1 Qqh QcNo QQ Qjy Qac Q3F QcLV Qaq QbD QN Qak Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YiCP {F}(e y:state 64 F)ev rec f0 bnd: ((f0=guestFn_op_call/\bnd=YFj) \/ (f0=guestFn_op_callcode/\bnd=cc_bnd)) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,bnd f=true ->(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->YcR(before_mark Yb5(Yh f0))e(has_room e ev rec)site f args) ->rjbL e ev rec e ->evaluate(before_mark Yb5(Yh f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(YiC3 e ev rec Fr Gap e y _ bnd funds_extra Yni _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:YFj f=true).
{ destruct Kind as[(_& ->)|(_& ->)];[exact B|unfold YFj;rewrite B;reflexivity]. }
clear B;rename C into B;unfold YFj,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B[Wr|Ext]Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&Fits)En Body Flow.
split;[exact(YfxT _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHG(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
apply(Y1y x z ev Fits);intros i I;unfold Yl;apply Keep;intros j J Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros;congruence.
Qed.
End QcNx.
Module QcNy.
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
Import QaD Qblu Q3q Qbfw Qbg4 QbwY Qcx QbDv Qsa QyV QjP QZ QT QU QkX Ql9 QbW Qao Qb9 Qbo QbE QFI QVd QFE QDc QRN QbO1 Qkg Qqh QaM QQ Qjy Qbd Qac QcNx QcLV Qaq QJ QbD Qab Qaj QN QG Qar QcNM.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition paid_ready(h:S)f0:=forall pre u tgt,evaluate(before_mark Yb5(Yh f0),h)=(None,pre) ->caller_path Yb5 tgt u(Yh f0)h ->Yx pre=Yx u ->Yghm pre u.
Theorem YiCQ(start e t:S)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_callcode ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) -> (YdO e t ev rec/\Yae t ev) \/ (exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\ has_room e ev rec en/\YiAh e en ev/\YBk en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(Yhc _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiCP e pre ev rec guestFn_op_callcode cc_bnd(or_intror(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YGN start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhFU start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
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
assert(Tail:qbb e ev rec m ->YdO e t ev rec/\Yae t ev).
{ intros(Bm&Pm).
pose proof(YOA m last e ev rec QFI.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ys7 QFI.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(Ysj e last t ev rec Et Bl)(proj2(Ytt last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YfxO u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yfyb cc_pay _ _ _ _(or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QFI.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAj e u en ev 242 _(or_intror eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y5E _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(Y1y pre en ev Fpre);intros;unfold Yl;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(YfxC en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQz en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
*apply(Ysj e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ytt mid m ev rec Em Pm)).
Qed.
Theorem YiCR(start e t:S)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_call ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) -> (YdO e t ev rec/\Yae t ev) \/ (exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\ has_room e ev rec en/\YiAh e en ev/\YBk en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(Yhc _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiCP e pre ev rec guestFn_op_call YFj(or_introl(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YGN start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhFU start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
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
assert(Tail:qbb e ev rec m ->YdO e t ev rec/\Yae t ev).
{ intros(Bm&Pm).
pose proof(YOA m last e ev rec QFI.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ys7 QFI.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(Ysj e last t ev rec Et Bl)(proj2(Ytt last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YfxZ u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yfyb YvO _ _ _ _(or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QFI.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAj e u en ev 241 _(or_introl eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y5E _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(Y1y pre en ev Fpre);intros;unfold Yl;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(YfxC en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQz en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
*apply(Ysj e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ytt mid m ev rec Em Pm)).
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
Import HostMemory.
Import Qbg4 Qsa QyV QT QU QbS1 Ql9 QbW QaF Qao Qb9 Qbo Qfo QbE QbF6 QbO1 Qkg Qqh QQ Qjy Qbd QcNy QcLV Qaq QJ QbD Qab Qaj QCf QgH QY QN QG QdS Qar QcNM.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiCS(s z:S)ev rec:=exists en mid,reached Yz s(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ YBk en/\YiAh s en ev/\qbb s ev rec en/\Yi5 en ev/\Yx z=Yx mid.
Theorem YiCT(start s t:S)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(YaY s(n2w 242)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(YaY s(n2w 242)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(YaY s(n2w 242)) ->paid_ready e guestFn_op_callcode) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YiCS s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(YiG Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(Yg9g s t ev rec(n2w 242)(fun z=>YiCS s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeA s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXu _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCQ start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeA t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAi s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXv _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxR start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeA t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YiCU(start s t:S)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjbL e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(has_room e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->paid_ready e guestFn_op_call) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YiCS s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(YiG Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(Yg9g s t ev rec(n2w 241)(fun z=>YiCS s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeA s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXu _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiCR start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeA t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAi s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXv _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxc start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(YeA t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcNz.
Module QcO0.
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
Import QgK Qqa QgV QaJ Qai QJ QN QG QmJ QcM5 QT Qab QRL QaF QbS2 Qah QQ Qac QcNn QcNp QcNr QcNR QcNQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSx QgR Qpx QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr QbW Qao.
Import ListNotations.
Import Qla Q2M QJo QbSC Qcm.
Import QcM6.
Import BBCall QbS8 BBCopy Qqa QcI QgV QbS2 QsT QaF Qcp FrameIterationWork Qa4 QbT Qam QcJk Qbq QaR QaH Qkr Qai Qaz QCW QG Qap QmJ Qqi Qar.
Import Qac QQ Qah QN QJ Qab QbW Qao QcK5 QbE QpO QbN Qbz Qkg QcNL QbM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbS8 BBCall QyV QUF QP4.
Import QcM8 QcMA QKN QcMC QcMH QYf Qfo QaG QSp QTM QbWk QdA QgT QY5 QcMI.
Import Qiv.
  Import Ql9 Qqi QcNv QcNw QcNy QcNz Qbg4.
Definition YiCV(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9i a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA0 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA4 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8c a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaH x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae a ev ->qbb a ev rec u \/YWP start a a u ev rec tail lower/\YiB2 a u.
Definition YiCW(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9i a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA0 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA4 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8c a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[241;242] ->forall ev rec tail root stack,YaH x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae a ev ->forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(YaY a(n2w(w2n op))) ->QcNy.paid_ready h(Yax(w2n op)).
Theorem YiCX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi8K start lower ->Yna start lower ->Yi8N start lower ->YiCW start lower ->YiCV start lower ->YiC1 start lower.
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
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(YdO a u ev rec/\Yae u ev) \/(exists z,YiCS a z ev rec/\u=set_locals(locals a)z) ->qbb a ev rec u \/YWP start a a u ev rec tail lower/\YiB4 a u(w2n op)).
{ intros[Ok|(z& (en&mid&Reach&ReturnG&Rows&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiB5(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_intror Rows)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(cbn[List.In]in Two;intuition congruence)Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8M a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypc bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(YgQ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycs a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMF(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiCU start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YTc input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9n input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi78 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi42 input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8J input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YMa 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5s _(Yi7M input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi7R input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6x input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YTc input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCM input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi78 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCO input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8J input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YMa 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5s _(Yi7M input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YiCI input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiCJ input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8M a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypc bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(YgQ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycs a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMF(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiCT start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YTc input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9n input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi78 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi42 input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8J input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YMa 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5s _(Yi7M input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6x input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YTc input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCM input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi78 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCO input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8J input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YMa 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5s _(Yi7M input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiCJ input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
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
Import QcLM Qbc QT QU QcLO Qod QaF Qao QEJ Qbo Qah QbO2 Qte QsF QQ QbM Qbd Qac QSp Qai Qaq QJ QfM QY Q3H QaK QN Qkl SiteTracker QG Qak.
Import QcLW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Theorem YiCY saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,YHx true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->Yi4f saved o ev rec en ->Yi4f saved o ev rec z.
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
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTo en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4C x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3z input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y77 en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(Yi4g saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(Yqe o last _ ev rec eq_refl(YDs o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YiCZ saved input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YVk(before_mark mark body)h(strlit "is_account_alive")Y8L ->YhW(before_mark mark body)h(Yi4f saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:Yi4f saved o ev rec(set_locals ls(dec_clock x)))by exact(Yi4h saved o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1(proj1 Ien))))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCY saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcO1.
Module QcO2.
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
Import QbcY Qbcj Qbch Qbcn Qb9g Qb9m QT Qa2 QU QcLc Qao QEJ Qah QbO2 QQ QbM Qac Qai QhN QJ QgT Qab Qaj QY QaK QN Qkl QrE QG Qae Qad QcLW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCa saved(o x z:S)ev rec:Yj z=Yj x ->Yi4f saved o ev rec x ->Yi4f saved o ev rec z.
Proof. intros E;exact(Yi4h saved o x z ev rec(f_equal Yx E)). Qed.
Theorem YiCb saved input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yi4f saved o ev rec s ->Yi4f saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZx _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YiCa saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycs s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf47 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YiCa saved o s x ev rec Ex I)as Ix.
destruct(Yfq x ev rec(proj1(proj1(proj1 Ix))))as(sp&Sp&Floor&Cap).
assert(Iy:Yi4f saved o ev rec y).
{ destruct Ix as(Ix&Fits).
split.
2:{ refine(Yi4g saved x y ev Fr Fits _);intros addr Hi.
apply(Yf3c x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
refine(YDs o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold YxW,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf3c x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(YiCa saved o y a ev rec Ea Iy)as Ia.
apply(YiCa saved o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4w input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxW ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YxW;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya8 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia&Fits).
split.
2:{ refine(Yi4g saved a b ev Fr Fits _);intros addr Hi.
refine(YgZe input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia. }
refine(YDs o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgZn \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgZn;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbN _ _(@YnJ _ name) (Yh guestFn_ws_storage_root_of) (All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgZm a b sp q Ma Spa Read).
- intros addr Hi;refine(YgZe input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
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
Import QbcY QT QU QcLf QcLO QcLe QcO2 QaF Qao Qbo Qte QsF QQ QbM QfO Qac QSp Qai Qaf Qaq QJ QgT QfM Qfn QnN QY QN Qkl SiteTracker QG Qak.
Import QcLW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiCc saved input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->Yi4f saved o ev rec en ->Yi4f saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr) (I&Fits).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycs en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoN en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4y input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoN en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yfq en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi40 input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YhJ o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(Yi4g saved en mid ev Fr Fits _);intros addr H.
exact(YKd input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
apply(YiCa saved o last z ev rec Frame).
pose proof(Ya8 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YiCb saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycs mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YiCa saved o mid x ev rec eq_refl(conj Im Fit))).
Qed.
Lemma YiCd saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YVk(before_mark mark body)h(strlit "account_deployable")deploy_seed ->YhW(before_mark mark body)h(Yi4f saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YiCc saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yi4h saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcO3.
Module QcO4.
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
Import Qbc QBj QfX Qky Q5e QcLS Qxy QcLT Qao Qb9 Qbo QDc Qbn QpM QAe QQ Qac Qaq Qaj QfM QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiCe(writers:funname->bool)f:=bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition YiCf(p:prog 64):=YfXg p||match p with panLang.Store a e=>Ywn[64;72;184]a e|_=>false end.
Definition YiCg writers:=Yjp YiCf(YiCe writers).
Example room_segments:YiCg Y1e(before_mark gc_m1 YbU)=true/\ YiCg YPy(before_mark gc_m2 Yhs)=true/\ YiCg YUY(before_mark Yto Yc4)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YiCh {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YN site f args ->YhW q s(qroom o ev rec)site f args.
Lemma YiCi {F}(s t o:state 64 F)ev rec stmt r writers:YiCg writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiCh o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Yi4U o x y ev rec E)).
assert(Calls:forall site f args,YF0(YiCe writers)f=true ->YN site f args ->YhW stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Yug;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YiCe in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yug;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Yug;exact(Yi4V stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YetV stmt s Q(fun x y=>Yi4U o x y ev rec) (fun p=>YiCf p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yi4U o x z ev rec(YdD _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YiCf in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply YfXh in Rc;subst q.
exact(Yi4W x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(Yi4X x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End QcO4.
Module QcO5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc9 QW6 Qbc8 Qbe9 Qcx Q6Y Qky QcMX Qb3b Qbo QaM QQ Qbd QJ Qaj QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Lemma YiCj(s w:S)k sh f args b:caller_path Yi8e Yhs w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\shape_of v=rt/\ caller_path Yi8e Yhs w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.
Lemma YiCk(en w:S):mapped en ->reached YbU en Yhs w ->exists pre,evaluate(before_mark gc_m1 YbU,en)=(None,pre) /\Yx pre=Yx w.
Proof.
intros M At.
pose proof(sequence_spine_path Yi8e Yi8g warming_closed YbU warming_spine en w Yhs(proj1 M)At eq_refl)as Path.
rewrite YgY9 in Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfQ9 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfQ9 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3b.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfQ9 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfQ9 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
rewrite sender_binding in Last.
destruct(YiCj _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Sh&Ty&Next).
rewrite YgYD in Next.
destruct(YiCj _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Sh2&Ty2&Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3b.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3b.YUv _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgYH _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
refine(YfM gc_m1 gc_t1(set_var(strlit "insufficient")val(set_locals(locals post)t))_ _ _).
rewrite YgY9;unfold post,x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite YgYD.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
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
Import HostMemory.
Import Qcx Qky Q5e QcMb QcLS QcO4 QKZ Qxy QcLT QcO5 Qao Qbo QQ Qac QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCl(en h w o:S)ev rec:mapped en ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->reached YbU en Yc4 h ->reached Yc4 h Yit w ->YiCh o ev rec(before_mark gc_m1 YbU)en Y1e -> (forall x,reached YbU en Yhs x ->YiCh o ev rec(before_mark gc_m2 Yhs)x YPy) ->YiCh o ev rec(before_mark Yto Yc4)h YUY ->qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1&K2&K3).
destruct(Yi8z en h Yc4(proj1 M)Reach(or_intror eq_refl))as(x&Enter&Path).
destruct(YiCk en x M Enter)as(pre&Run&Data).
pose proof(Yi4U o pre x ev rec(eq_sym Data) (YiCi en pre o ev rec _ None Y1e K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(YfM _ _ _ _ _ Path)as(mid&Run2&Data2).
pose proof(Yi4U o mid h ev rec(eq_sym Data2) (YiCi x mid o ev rec _ None YPy K2(path_mapped _ _ _ _ M Enter)Fe Gap(Middle x Enter)Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(YfM _ _ _ _ _(Yi9Y _ _ _ start_spine_checked(proj1 Mh)Site))as(stop&Run3&Data3).
exact(Yi4U o stop w ev rec(eq_sym Data3) (YiCi h stop o ev rec _ None YUY K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End QcO6.
Module QcO7.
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
Import QT QcLO Qod QaF Qao Qbo Qkg Qte QsF QQ Qac QSp Qai Qaq QJ QfM QY QN Qkl SiteTracker QG Qak.
Import QcLW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCm saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YVk(before_mark mark body)h(strlit "get_account")Y8L ->YhW(before_mark mark body)h(Yi4f saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4I input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(Yi4g saved x z ev Fe Fits);intros addr A.
exact(YKd input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Re RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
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
Import QVU Qbw QaD QZ QT QU Qky Q5Y Qcl Qao Qbo QbO2 Qkg Qte QsF QQ Qbm Qkm Qaq Qab Qbu QfM Qbk QDq QjN QaK QN Qkl Qau SiteTracker Qc2 QiF Qae Q5x Qad.
Import QcLW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Theorem YiCn {F} saved(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Ybi s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YM2 en fin hp r addr(n2w 1)rv(YyR s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YYo en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YDs o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
intros Fit;apply(Yi4g saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiCo saved(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi5A s ev ->YN site(strlit "warm_address")args ->YhW(before_mark gc_m2 Yhs)s(Yi4f saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi5C s o ev rec site args M Fe Gap(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YXT)s site x)in Route.
assert(E:x=s).
{ destruct(YeE _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeOB _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(Yfq s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCn saved en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(YyR s en hp row eq_refl Ready)Hp Lim Addr(Yqe o s en ev rec eq_refl Ix)Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4W en z ex(proj1 M)Body).
Qed.
End QcO8.
Module QcO9.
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
Import Qky Q5e QcMc QcLS Qxy QcLT QcO1 QcO3 QcLX QcO6 QcO7 QcO8 QaF Qao Qah QQ Qac Qai QJ QY QN QG Qp7 QcMu.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiCp input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz a(YfG d)e ->inputs92 d e ev rec -> (forall en,reached(YfG d)e YbU en ->qroom e ev rec en) ->forall h w,reached(YfG d)e Yc4 h ->reached Yc4 h Yit w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rd))as Map.
destruct(Yi90 d e h(proj1 Map)Rh)as(en&At&Path).
destruct(G en At)as(Get&Inc&Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
refine(YiCl en h w e ev rec Me Fr Gap(Seed en At)Path Rw _ _ _).
- intros site f args Name Here;unfold Y1e in Name;apply bool_decide_spec in Name;subst f.
exact(YiCm None input ctxt s0 k lower a u en e ev rec gc_m1 YbU site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YPy in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCo None s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCZ None input ctxt s0 k lower a u s e ev rec gc_m2 Yhs site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCd None input ctxt s0 k lower a u s e ev rec gc_m2 Yhs site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold YUY,YRq in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+exact(Yi4j None input ctxt s0 k lower a u h e ev rec site args D U P Site(reached_trans _ _ _ _ _ _ Rd Rh)Body Low(path_mapped _ _ _ _ Map Rh)Fr Gap Here(proj1(T h Rh))).
+exact(Yi4k None input ctxt s0 k lower a u h e ev rec Yto Yc4 site args D U P Site(reached_trans _ _ _ _ _ _ Rd Rh)Body Low Fr Gap Here).
Qed.
End QcO9.
Module QcOA.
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
Import QbdE QB3 Qblu QTy Qbcv Qbcu Qbcq QcM0 Qan Qaa Qao Qcr Qqh QQ Qac QCf QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Lemma YiCq(x y o:S)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x/\Yi5 x ev ->rjbL o ev rec y/\Yi5 y ev.
Proof.
intros Fe Gap H(I&Fits).
split;[exact(Yi6W x y o ev rec hp stop Fe Gap H I)|].
refine(Y1y x y ev Fits _).
intros i[-> | ->];apply(fresh_high _ _ _ _ H);destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCr(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y6g(creation_prefix second)h(fun x=>rjbL h ev rec x/\Yi5 x ev).
Proof.
intros M Layout Fe Gap.
apply YgaF;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YiCq x z h ev rec hp(Yab hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygb3 h en second _ M Layout Visit)as ScratchE.
destruct(YgaI en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(YgaG x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaH e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6U e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6V e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End QcOA.
Module QcOB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc Qbcp Qbwu Qblu Qbcq QNz QBj QbF8 Qao Qqh QcNo QAe QQ Qff Qac Qaq QJ QbD QCf QY QN.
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
Local Abbreviation Inv:=(fun x=>Entry x/\Yi5 x ev).
Lemma YiCs(h y:state 64 F)early second:mapped h -> (forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcR(creation_cut early second)h Inv site f args) ->Y6g(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yjp(pair_store second n)(effect_function(Yga0 second)5)q=true ->Yej(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YiC2 o ev rec Fr Gap h(creation_cut early second) (Yga0 second) (fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold Yga0 in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]]; [left;apply andb_true_iff in Core;exact(proj1 Core) |right;left;unfold YfY4 in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold Yga0 in B;destruct W as[W|Extra]; [rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R]; [unfold YfY4 in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]] |];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(Yga2 _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(Yga2 _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhFy early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhFx,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YdD _(Yb3 8)YhFx ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(QcNo.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(Ygud e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(YkT _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywr _ e ev rec Me Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
End Prefix.
End QcOB.
Module QcOC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbwY QT QcLu Qky QcMT QcM3 QcOA QkX Qan QaF Qao Qcr Q49 QcOB Qqh QQ Qa9 Qac QcNw Qai QJ Qab QCf QY QN QG Qp7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCt input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall en,reached(YfG d)e YbU en ->Yi5 en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YZN d e en(proj1 M)At)as(pre&Run&Frame).
assert(Full:rjbL e ev rec pre/\Yi5 pre ev).
{ refine(YiCs e ev rec Fr Gap e pre false d M _(YiCr e ev rec d M Scratch Fr Gap) (proj1 Seed)Run).
intros site f args[-> | (-> & ->)]Here.
- intros x p ls rt r z At0(Ix&Fits)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At0 Here)as(site' &Root' &Here').
split;[exact(YGN start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(YhFU start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits).
- refine(YiCO input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi62 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target Hit Here Enter). }
change(Yi5(Yj en)ev);rewrite Frame;exact(proj2 Full).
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
Import Qbc QgS QbwX QNz QBj QZ QT QqB Qcl Qaa Qao Qb9 QsY Qqh QAe QQ Qjy QfO Qff Qac Qaq QbD Qaj Qbu QlW Qly QN Qak Qa6 QkX QKH Qbn Qzn QhK QiH Qq0 QaI QJ Qkj QYe QG Qab QaU Qbo QRh QdZ QbW Qfs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
  Definition launch_cell {F}(o:state 64 F)ev rec base off(x:state 64 F):=rjbL o ev rec x/\Yl x base off=Yl o base off.
Definition YSY(ev base:word 64)off:= (base=ev/\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.
Lemma YiCu {F}(x:state 64 F)ev rec base off:YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->YSY ev base off ->let a:=(base+n2w off)%w in YmS ev rec a/\Ye9 ev rec a/\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live[(-> & ->)|Low].
- exact(Y9b x ev rec Fe Gap Live).
- exact(YWE x ev rec _ Fe Gap Live Low).
Qed.
Lemma YiCv {F} base off(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z base off=Yl x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCw {F} base off(x z o:state 64 F)ev rec a e r:Ywn[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->Yl z base off=Yl x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yl;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem YiCx base off(start e o:state 64 HostMemory.HostMemory)f0 ev rec mark bound special q:Yjp special(effect_function bound 5)q=true ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall site f args,bound f=true ->YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall site f args,bound f=true ->YsJ f=false ->YN site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall p,special p=true ->Yni p=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->Yej(before_mark mark(Yh f0))e(launch_cell o ev rec base off)p) ->Yej(before_mark mark(Yh f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(YBB _ e Q T _(YpZ _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(YsJ f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkT _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCu x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YDC _ e ev rec _ _ M Fe Gap Clear site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSw(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkT _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCu x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YDC _ e ev rec _ _ M Fe Gap Clear site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ rewrite<-Slot;unfold Yl;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite Yo by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(YgX mark _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
split.
2:{ exact(eq_trans(YiCv base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(YGN start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(Yni part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At(Ix&Slot)Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(YiCw base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(YfxE x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Theorem YiCy base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r mark bound:Yjp Yni(effect_function bound 5)(before_mark mark(Yh f0))=true ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall site f args,bound f=true ->YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall site f args,bound f=true ->YsJ f=false ->YN site f args ->YcR(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(before_mark mark(Yh f0),e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(YiCx base off start e o f0 ev rec mark bound Yni _ Check Cs Root M Fe Gap Loc Writers Other _ e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.
Theorem YiCz base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(Ydw(Yh f0),e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yjp Yni(effect_function YsJ 5)(Ydw(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YiCy base off start e y o f0 ev rec r YgC YsJ Check Cs Root M Fe Gap Loc(fun site f args _=>Writers site f args)_ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End QcOD.
Module QcOE.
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
Import QbdE QB3 QTy Qbcv Qbcq QT QcM0 Qan Qaa Qao Qcr QKH QQ QJ QN Qae Qad QRh Qav Qc7 Qdr Qea Qdo Qe8.
Open Scope N_scope.
Definition YiD0(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address") |_=>false end.
Lemma YiD1:forallb(YaF YiD0 Qc7.writer_family)(functions guestAst)=true/\ forall second,YD7(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros[];vm_compute;reflexivity]. Qed.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Lemma YiD2(h en:S)second msg f args size b(hp:word 64):mapped h ->Yhyt h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yn en(Yab hp size) ->w2n hp<=w2n Yy ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:Ykf(Ylf(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiD0(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(YpP YiD0 _ h en _ _(proj1 YiD1) (proj1 M)(proj2 YiD1 second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yn in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yy)with 2952790016 in*.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
unfold Yab in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End QcOE.
Module QcOF.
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
Import Qbc QbdE Qbcp QB3 QTy Qbcv Qbcu Qbcq QBj QZ QT QcM0 QbF8 Qan Qaa Qao Qcr Q49 Qbn QKH Qqh QAe QQ Qff Qac Qaq QJ QbD QcOD QN QG Qae Qad QcOE QRh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Definition YiD3(h:S)ev base off:= (base=ev/\off=112) \/ (Yhyt h base/\off=32).
Lemma YiD4(h:S)ev rec second base off:YiD3 h ev base off ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y6g(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply YgaF;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygb3 h en second _ M Layout Visit)as ScratchE.
destruct(YgaI en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yn e(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yab hp size)).
{ refine(YgaG x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaH e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6U e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6V e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6W x z h ev rec hp(Yab hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yl.
destruct Loc as[(-> & ->)|(Root& ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->.
destruct(YiD2 h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.
Lemma YiD5(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y6g(creation_prefix second)h(Yi3i h ev rec).
Proof. exact(YiD4 h ev rec second ev 112(or_introl(conj eq_refl eq_refl))). Qed.
Lemma YiD6 base off(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:YSY ev base off ->panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->YcR(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->Y6g(creation_prefix second)e(launch_cell o ev rec base off) ->launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,Yjp(pair_store second n)(effect_function(Yga0 second)5)q=true ->Yej(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(YiCx base off start e o _ ev rec YjF _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(Yga2 _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia)tail Next)). }
all:intros site f args B;unfold Yga0 in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+unfold YfY4 in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YfY4 in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e(launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _(Live&Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
}
exact(Scan 2%nat _(Yga1 second)e r y(reached_root _ _)Ie Run Flow).
Qed.
Lemma YiD7(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->YcR(creation_prefix second)e(Yi3i o ev rec)site f args) ->Y6g(creation_prefix second)e(Yi3i o ev rec) ->Yi3i o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->YaZ r ->Yi3i o ev rec y.
Proof. exact(YiD6 ev 112 start e y o second ev rec r(or_introl(conj eq_refl eq_refl))). Qed.
End QcOF.
Module QcOG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB3 QT QcLu QcM3 Qan QaF Qao Qcr Q49 Qbn QKH QQ Qa9 QcNw Qai QJ QcNt QcOF QY QN QG Qp7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiD8 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Yi3i e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
refine(YiD7 start e pre e d ev rec r C Root M Fr Gap _(YiD5 e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here.
refine(YiCE _ e e ev rec site _ args Fr _).
refine(YiCN input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi62 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End QcOG.
Module QcOH.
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
Import QaD QH5 QZ QT Qsu QCe Ql9 QbW Qcl Qao QaN Qam QaG Q61 QbDs QaU Qqh QQ QuO Qac Qbm QcOD Qaa Qa60 QbDp QN Qkj Qk4 QbDx Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YiD9 ev base off i:YH ev ->YSY ev base off ->i<=232 ->i<>112 -> (base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(Floor&Roof&_) [(-> & ->)|Low]I Ne E.
- apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiDA {F} base off(s t:state 64 F)ev:mapped s ->YH ev ->YSY ev base off ->YF s ev ->evaluate(Yqy,s)=(None,t) ->Yl t base off=Yl s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[Yqy evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycn s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybt entry ev 64)(Ybt entry ev 72)(Ybt entry ev 192)Call)as(_&_&_&Other).
unfold Yl;apply Other;apply(YiD9 ev base off _ Fr Loc);lia.
Qed.
Lemma YiDB {F} base off(s t:state 64 F)ev rec r:mapped s ->YH ev ->YSY ev base off ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(YR3,s)=(r,t) ->Yah r ->Yl t base off=Yl s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:YdO s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(Yvo 64 "gas",s)=(None,u) /\ evaluate(Yvo 72 "reservoir",u)=(None,v) /\evaluate(Yqy,v)=(None,w) /\ evaluate(YKe,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(YaE(Yvo 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvo 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaE Yqy _ _ _ _ eq_refl End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YGX(Yvo 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGX(Yvo 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGX Yqy _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u&v&w&A&B&Cond&Push).
pose proof(Yfx8 s u s ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfx8 u v s ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfx9 v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(YiCu w ev rec base off Fr Gap(proj1 Iw)Loc)as(Cls&_&Words&Apart&_).
assert(Ptr:Yl t base off=Yl w base off)by exact(Yf8w _ w t ev rec 2 _ _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow||contradiction)).
rewrite Ptr.
rewrite(YiDA base off v w ev Mv Fr Loc(proj1(proj1(proj1 Iv)))Cond).
destruct(YapA _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(YapA _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybm _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yl;rewrite Other,Keep by(apply(YiD9 ev base off _ Fr Loc);lia);reflexivity.
Qed.
Theorem YiDC {F} base off(s t:state 64 F)ev rec flag:mapped s ->YH ev ->YSY ev base off ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yl t base off=Yl s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfQp s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdO s u ev rec).
{ apply(Yfx7 s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
pose proof(YiDB base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold Yl in*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiD9 ev base off _ Fr Loc);lia.
Qed.
End QcOH.
Module Q9f.
Import QcOD QcOH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBj QZ QT Qpl QU Qao QaI Qb9 QVd QFE QDc Qbn QbO1 Qkg Qte QQ QuM Qac QJ Qaj QlW QN Qkj Qak QaA Qaq.
Import QAe Qbc QfX QpM QfM SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YiDD {F} base off(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->Yl z base off=Yl x base off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEn F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBb _(Yn2 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9F entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yl;apply Keep;intros i In.
apply(YiD9 ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Definition YL6(p:prog 64):bool:=YfXg p||match p with panLang.Store a e=>Ywn[64;72;184]a e|_=>false end.
Definition Y2f {F} base off(s o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yl x base off=Yl s base off.
Lemma YiDE {F} base off(s t o:state 64 F)ev rec stmt r bound:Yjp YL6 bound stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->qbb o ev rec s -> (forall site f args,bound f=true ->YfXy f=false ->YN site f args ->YhW stmt s(Y2f base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Y2f base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yl x base off=Yl s base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(Yqe o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)by(intros x z E(H&Slot);split;[exact(Yqe o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YF0 bound f=true ->YN site f args ->YhW stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yug;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfXy f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
unfold YfXy in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YXD _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(YiCu x ev rec base off Fe Gap(proj1(proj1 Ix))Loc)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(YDC _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+apply bool_decide_spec in Credit;subst f.
split;[exact(YfxU _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXp Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHG(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YiD9 ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(YetV stmt s Q Same(fun p=>YL6 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(YdD _(Yb3 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YL6 in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXh in Rc;subst q.
exact(conj(Yfxj x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YiDD base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(Yfxk x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yl.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Body)));apply(YiD9 ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Lemma YiDF {F} base off(s t o:state 64 F)ev rec stmt r: (stmt=YAc \/stmt=YCR) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yl t base off=Yl s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yjp YL6 YfXy stmt=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YiDE base off s t o ev rec stmt r YfXy Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
Definition YiDG {F}(s o:state 64 F)ev rec:=Y2f ev 112 s o ev rec.
End Q9f.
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
Import Qbc QBj QZ Qky Qaa Qao Qbo QVd QFE Qbn Qkg Qte QAe QQ Qac Q3F Qaq Q9f QN Qak.
Import QfM Q5e SiteTracker QcOD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YiDH:Yjp YL6(YGD Y1e)(before_mark gc_m1 YbU)=true/\ Yjp YL6(YGD(fun _=>false))YfY9=true/\ Yjp YL6(YGD YPy)(before_mark gc_m2 Yhs)=true/\ Yjp YL6(YGD YRq)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiDI {F} base off(s t o:state 64 F)ev rec stmt r writers:Yjp YL6(YGD writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->qbb o ev rec s -> (forall site f args,writers f=true ->YN site f args ->YhW stmt s(Y2f base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Y2f base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(YiDE base off s t o ev rec stmt r(YGD writers)Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold YfXy in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold YGD in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yug;refine(reader_invocation stmt s(Y2f base off s o ev rec)_ Ar _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(Yqe o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply Yug;intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(Yfxi _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHG(set_locals ls(dec_clock x))z ev _ YbOU r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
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
Import Qcx QjP QBj QZ Qky Qao Qbo QaU QCS Qbn Qkg Qte QaM QQ Qac Qaq QJ Qab QcOI Q9f QN QSE QfM Q5e QcOD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(Y2f base off en o ev rec).
Definition YiDJ p(s:state 64 F) (writers:mlstring->bool):=forall site f args,writers f=true ->YN site f args ->YhW p s(Y2f base off s o ev rec)site f args.
Definition YiDK:=YiDJ(before_mark gc_m1 YbU)en Y1e/\ (forall s,reached YbU en gc_col s ->YiDJ gc_col s YRq) /\ (forall s,reached YbU en Yhs s ->YiDJ(before_mark gc_m2 Yhs)s YPy).
Hypotheses(M:mapped en)(Fe:YH ev)(Gap:w2n rec+104<=w2n ev)(Loc:YSY ev base off).
Lemma YiDL s t p r writers:Yjp YL6(YGD writers)p=true ->mapped s ->YiDJ p s writers ->Inv s ->evaluate(p,s)=(r,t) ->YaZ r ->Inv t.
Proof.
intros Check Ms Sites(Bank&Slot)Run Flow.
destruct(YiDI base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q&E).
exact(conj Q(eq_trans E Slot)).
Qed.
Lemma YiDM p mark c a b(s t:state 64 F)r first arm:prefix_target mark[]p=Some(Seq(If c a panLang.Skip)b) ->Yjp YL6(YGD first)(before_mark mark p)=true ->Yjp YL6(YGD arm)a=true ->YiDJ(before_mark mark p)s first ->(forall u,reached YbU en a u ->YiDJ a u arm) ->reached YbU en p s ->Inv s ->evaluate(p,s)=(r,t) ->Yah r ->Inv t \/exists m last,reached YbU en b m/\Inv m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s/\ reached YbU en(Seq(If c a panLang.Skip)b)u/\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhc _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEL _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Inv y).
{ intros y v E G;exact(YiDL s y _ v first K Ms Start Is E G). }
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
assert(Iu:Inv u).
{ split;[exact(Yqe o pre u ev rec(eq_sym Data)Ipre)|].
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->YaZ v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiDL u m _ v arm L(path_mapped _ _ _ _ M Site) (ArmSites u SiteB)Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank&E).
split;[exact(YhJ o last t ev rec Exit Bank)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.
Theorem YiDN t r:YiDK ->qbb o ev rec en ->evaluate(YbU,en)=(r,t) ->Yah r ->Inv t \/exists m last,reached YbU en Yc4 m/\Inv m/\ evaluate(Yc4,m)=(r,last) /\Yj t=Yj last.
Proof.
intros(Get&Inc&Reads)Seed Run Flow.
destruct YiDH as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct(YiDM _ _ _ _ _ en t r _(fun _=>false)C1 K1 K2 Get(fun x _ site f args N=>False_rect _(Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct(YiDM _ _ _ _ _ m last r _ _ C2 K3 K4(Reads m Visit)Inc Visit Im Rest Flow)as[(B&Slot)|(u&z&Hit&Iu&Body&Final)].
- left;split;[exact(YhJ o last t ev rec Exit B)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.
Definition YiDO {F}(en o:state 64 F)ev rec M Fe Gap:=YiDN ev 112 en o ev rec M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcOJ.
Module QcOK.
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
Import QT Qky Q5e QcLO QAO QcLP QcO1 QcO3 QcLX QcO7 QcO8 QaF Qao QaU Qkg Qte QsF QQ QbM QfO Qac Qai Qaq QJ Qab QcOJ Q9f QfM QY QN SiteTracker QG QcMu Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDP input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YVk(body)h(strlit "increment_nonce")Yi4N ->YhW(body)h(YiDG h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Slot)Enter Body Fl.
split;[exact(Yi4P input ctxt s0 k lower a u h o ev rec body site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd At)(YPs x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4i(Some h)input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yqe o x _ ev rec eq_refl Ix)Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Theorem YiDQ input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi9O ev en ->qbb o ev rec en ->evaluate(YbU,en)=(r,t) ->Yah r ->YiDG en o ev rec t \/exists m last,reached YbU en Yc4 m/\YiDG en o ev rec m/\ evaluate(Yc4,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start U P Site R Body Low Me Fr Gap(Get&Inc&Others)Init Run Flow.
refine(YiDO en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold Y1e in Name;apply bool_decide_spec in Name;subst f.
exact(YiCm(Some en)input ctxt s0 k lower a u en o ev rec gc_m1 YbU site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YRq in Name;apply bool_decide_spec in Name;subst f.
exact(YiDP input ctxt s0 k lower a u s o ev rec gc_col site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YPy in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCo(Some s)s o ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCZ(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCd(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcOK.
Module QcOL.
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
Import Qcx QjP Qkp QBj QZ Qky Q5e QcLO QcLP Qxy QcLT QcLX QaF Qao Qbo QaU QCS Qbn Qkg Qte QaM QQ Qac Qai QJ Qab QcOI QcOK Q9f QY QN QG QSE QcMu QcOD QcOJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yto Yc4).
Lemma YiDR:Yjp YL6(YGD YUY)prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiDS(w last:S)ret:evaluate(Yit,w)<>(Some(panSem.Return ret),last).
Proof.
unfold Yit;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.
Definition YiDT base off(en o t:S)ev rec r:=exists h z w last v,reached YbU en Yc4 h/\qbb o ev rec h/\Yj t=Yj z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yit w/\Y2f base off en o ev rec w/\ evaluate(Yit,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Definition YiDU(en o t:S)ev rec r:=YiDT ev 112 en o t ev rec r.
Theorem creation_launch_cell base off(en o t:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (Y2f base off en o ev rec t \/exists h z,reached YbU en Yc4 h/\Y2f base off en o ev rec h/\ evaluate(Yc4,h)=(r,z) /\Yj t=Yj z) -> (forall h,reached YbU en Yc4 h ->YiDJ base off o ev rec prefix h YUY) ->Yah r ->Y2f base off en o ev rec t \/YiDT base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h&z&At& (Bank&Slot) &Rest&Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Y2f base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:Y2f base off h o ev rec pre).
{ refine(YiDI base off h pre o ev rec _ v YUY YiDR Mh Fr Gap Loc Bank(Sites h At)Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Yto(Seq Yit(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbU en(Seq Yit(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yit(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhc _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEL _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B&E);split;[exact(YhJ o z t ev rec Exit B)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Check pre None Exec Logic.I)as(Ipre&Saved).
assert(Iw:Y2f base off en o ev rec w).
{ split;[exact(Yqe o pre w ev rec(eq_sym Data)Ipre)|].
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold YiDT;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDS w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
Theorem YiDV input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi9O ev en -> (forall h,reached YbU en Yc4 h ->YVk prefix h(strlit "increment_nonce")Yi4N) ->qbb o ev rec en ->evaluate(YbU,en)=(r,t) ->Yah r ->YiDG en o ev rec t \/YiDU en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap(or_introl(conj eq_refl eq_refl)) (YiDQ input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow)_ Flow).
intros h At.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold YUY,YRq in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4j(Some h)input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(Yi4k(Some h)input ctxt s0 k lower a u h o ev rec Yto Yc4 site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End QcOL.
Module Qsc.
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
Import QB3 QZ Qky QcMT QcLZ Qxy QcLT QaF Qao QaU Qbn Qte QKH QQ Qac Qai QJ Qab QcOL Q9f QY QN QG Qp7 QcMu Qkg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YJS(d:bool)(e:S)ev rec:=inputs92 d e ev rec/\ (forall h,reached(YfG d)e Yc4 h ->forall w last ex,tail_active h ->reached Yc4 h Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4o w) /\ (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Yi3i e ev rec pre).
Definition YiDW d(e t:S)ev rec r:=r=Some(panSem.Return(ValWord(n2w 1))) /\ exists h z w last,reached(YfG d)e Yc4 h/\qbb e ev rec h/\Yj t=Yj z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yit w/\YiDG e e ev rec w/\ evaluate(Yit,w)=(None,last) /\Yj t=Yj last.
Theorem YiDX input ctxt s0 k lower(a u e en t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->reached(YfG d)e YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YJS d e ev rec ->evaluate(YbU,en)=(r,t) ->Yah r ->YiDG e e ev rec t \/YiDW d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap((G&Tail) &Seeds&Setup)Run Flow.
destruct(YZN d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
pose proof(YhJ e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:Yl en ev 112=Yl e ev 112).
{ unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(reached_trans _ _ _ _ _ _ Handler At)as R.
destruct(YiDV input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low(path_mapped _ _ _ _ Me At)Fr Gap(G en At) (fun h V=>proj1(Tail h(reached_trans _ _ _ _ _ _ At V)))Init Run Flow)as[(Bt&End)|(h&z&w&last&v&V&Hbank&Zframe&Rest&Call& (Bw&Ptr) &Test&Exit&Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(reached_trans _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> &Ret)|(-> &ex& ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(Yi4s input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ Rh Call))Body Low Fr Gap(Seeds h Rh w last ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank))))Call Test)Bw Test)as(B&Keep).
left;split;[exact(YhJ e last t ev rec Exit B)|].
unfold Yl;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End Qsc.
Module QcOM.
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
Import QcLZ QcLT.
Import QgR QbSC QgK BBCall BBCopy QdA QcI QZ Qky QcLr QcMa QcLv QcMc QcMk QcMh QcMl QcMn QcMZ Q9p Q9q Q5Y QgV Qaw QbW Qan QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qah QaJ Qcm Qzy QbEx QbEy Qcr Qsr Qqh Qbq QaR QQ QaH Qkr Qac Qai Qaz QJ Qaj QY QN QCW QG Qap QmJ Qp7 QcMu QcMw QcMx.
Import QT Qbo Qfo QcMy QcLO QcLP Qxy Qab Qkg Qar QbS2 QbS8 Qqa QrH QhZ QcNG QpO QbN Qbz QcO0 QbE QcN0 Qy3 QcO9 QcOC QcMT QCf Qte QcNQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QzS Q9G QcOG Qsc QZ.
Definition YiDY(watch:option(word 64))(a w:RunState):=forall anchor,watch=Some anchor ->Ywv w anchor/\Yl w anchor 32=Yl a anchor 32.
Definition YiDZ(track:bool) (watch:option(word 64)) (a u:RunState)ev rec:=exists w mid,YiDY watch a w/\(track=true ->Yl w ev 112=Yl a ev 112) /\reached Yz a Yit w/\qbb a ev rec w/\Yi5 w ev/\ Yi9i w/\(forall anchor,YiB0 a u anchor ->Ywv w anchor) /\ (exists b,reached Yz a(nonce_tail false)b/\ FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\ evaluate(Yit,w)=(None,mid) /\Yj u=Yj mid.
Definition YiDa:=YiDZ false None.
Definition YiDb(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9i a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA0 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA4 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8c a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaH x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae a ev ->forall z,YiAW a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiDa a u ev rec ->YWP start a a u ev rec tail lower/\YiB2 a u.
Theorem YiDc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->YZ a ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yae a ev ->forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->reached QG.entry_call start(YfG d)e ->Yj e=Yj a ->(pair_ready d e ev rec/\ forall h,reached(YfG d)e Yc4 h ->YVk(before_mark Yto Yc4)h(strlit "increment_nonce")Yi4N/\ (forall w,reached Yc4 h Yit w ->Yi5 w ev)) /\ YJS d e ev rec/\ (forall h,reached(YfG d)e Yc4 h ->tail_active h ->forall w last v,reached Yc4 h Yit w ->evaluate(Yc4,h)=(Some(panSem.Return v),last) ->Yi9j h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(YiAU input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(YiAT start lower M H100)as H99.
pose proof(YiAR input ctxt s0 k lower D M U P H99)as H98.
pose proof(YiAP start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9Q a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypc bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(b1&p1&rows1&n1&bo1&arr1&tx1&log1&builder1&msg1&fence1&first1&_&_&_&Both).
intros d e Op Handler Root Ea.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8n input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(YfG d)e YbU en ->reached YbU en Yhs w ->Yi5A w ev/\Yi5D w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi8k input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y6Z a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfG d)e YbU en ->reached YbU en branch t -> (branch=gc_col \/branch=Yc4) ->Yi96 t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi9E input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi9F w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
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
split;[exact Row|split;[exact(Yi5I w ev Mw Seed)|]].
exact(Yi5q input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi90 d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h Yc4 AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4t input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(YiD8 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(Yi9P input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(YiCp input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(YZN d e en(proj1 Me)R)as(pre&RunP&Eq).
pose proof(Prefix e None pre(reached_root _ _)I RunP Logic.I)as Ip.
split.
+exact(YhJ e pre en ev rec Eq(conj(proj1 Ip)(proj1(proj2 Ip)))).
+exact(YiCt input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))en R).
Qed.
Theorem YiDd input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->YiDb start lower ->YiCV start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(YiDc input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->forall z,YiAW a z ev rec(if d then 245 else 240) ->u=set_locals(locals a)z ->YiDa a u ev rec).
{ intros d Op z(e&value&t&h&last&Handler&Ea&Hrun&Ez&AtH&Ih&Rlast&Et)Exit.
assert(Decl:Yh(Yax(if d then 245 else 240))=YfG d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea))h AtH)as(SeedN&Fits).
destruct(Yi9S input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w&mid&Sc&Iw&Call&Last).
pose proof(proj2(proj2(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiB0 a u anchor ->Ywv w anchor).
{ intros anchor Seed.
assert(Final:Yj u=Yj last)by(rewrite Exit;change(Yj z=Yj last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(YiAz anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj Iw(conj(Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(Yj z=Yj mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAX start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAY start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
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
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QXM Qsa QZ QU QVm QaF Qao QFI QaU QRN Qbn Qte Qqh QQ Qbd Qac Qai QJ Qab Qsc Q9f QYe QN QG Qkj Qp7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiDe input ctxt s0 k lower(a u e t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YJS d e ev rec ->evaluate(YfG d,e)=(r,t) ->Yah r ->YiDG e e ev rec t \/ ((exists v,r=Some(panSem.Return v)) /\YiDW d e t ev rec(Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B&Pl&_) &Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(fun result=>YiDX input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(B&Ptr)|(Bad&_)];[|discriminate Bad].
left;split;[exact(YhJ e mid t ev rec Back B)|].
unfold Yl;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVm.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(Eq&h&z&v&last&Visit&Hbank&Zframe&Rest&Reach&W&Test&Exit)].
+left;pose proof(YhJ e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
split.
*apply(YhJ e w t ev rec Back).
split;[exact(YOA post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(Ys7 _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
*destruct(Y9b post ev rec Fe Gap(proj1 Bp))as(Cls&_&Words&Apart&_).
unfold Yl;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yf8w _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4N post w _ Hs Tail)as(ret& ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:Yj t=Yj mid).
{ rewrite Back,(QFI.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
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
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QZ QT QU QbF9 Qf6 QbW QaF Qao Qfo Qah QQ Qbd Qac Qai Qaz QJ Qab Qaj QcON Qsc QYe QgH QN QG Qap QfN Qp7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiDf input ctxt s0 k lower(a u:S)op ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec -> (forall(d:bool)h,op=(if d then 245 else 240) ->reached Yz a(YfG d)h ->Yj h=Yj a ->YJS d h ev rec/\ (YiDW d h u ev rec(Some(panSem.Return(ValWord(n2w 1)))) ->Yl u ev 112=Yl h ev 112)) ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfG d)by(rewrite Kind;destruct d;reflexivity).
pose proof(YiG Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(Y9b a ev rec Fe Gap Sx)as(_&Hand&_).
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfYC _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx&Normal).
assert(Back:Yj(set_locals(locals a)z)=Yj t')by exact HEnd.
assert(Slot:Yl h ev 112=Yl a ev 112)by(unfold Yl;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
destruct(YiDe input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Ctx HRun Logic.I)as[(_&Eq)|(_&Live)].
+unfold Yl;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+apply Normal.
destruct Live as(Ret&b&y&w&last&At&Bh&Ez&Hit&Bw&Start&Test&End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfYD _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDe input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &Keep)|((v&Bad) &_)];[|discriminate Bad].
assert(Slot:Yl z ev 112=Yl a ev 112).
{ unfold Yl in Keep|-*;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal(@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeA t' z ev rec MGz St)as Sz.
pose proof(YI _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOO.
Module QcOP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfC QlV QT QU Qam QCA QzQ QJ Qab QN Qa1 QF9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDg(s t:S)ret parent prev msg:YY4 s parent prev msg(n2w 2) ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists en last z,reached(Yh guestFn_start_child)s Yfi en/\ YY4 en parent prev msg(n2w 2) /\evaluate(Yfi,en)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ reached(Yh guestFn_start_child)s YgM(YiP s) /\ evaluate(YgM,YiP s)=(None,z) /\en=z/\Y9N s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in Body end.
assert(B:YY4 u parent prev msg(n2w 2)).
{ destruct Bind as(C&Ev&Rec&Msg&Kind);unfold YY4,u,Ya;cbn[set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A&N).
destruct(YdAG _ _ _ _ _ _ _ _ _ A B Body)as(u1&Step1&B1&T1).
destruct(YOa _ _ _ _ _ _ _ T1)as(Guard&T2).
destruct(YdAG _ _ _ _ _ _ _ _ _ N B1 T2)as(en&Step3&B3&T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as<-.
split;[reflexivity|].
change(evaluate(YgM,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply YggH;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn[YgM Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind))))in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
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
Import QbfP QlV Qhh QT QU QD4 QcLZ Qxy QbW QcOP QCA QxG QzQ QJ Qab Qbk QY QN QF9 QcN0 QdA QgL Qb3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDh(s t:S)ev rec:code s=Yi ->Yi9i s ->YaB s ev rec ->evaluate(Yit,s)=(None,t) ->exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\ Yi9i en/\Ya en(strlit "kind")(n2w 2) /\ (forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\ reached Yit s YgM en/\Yj en=Yj s/\ evaluate(YgM,en)=(None,z) /\caller=z/\ reached Yit s Yfi caller/\YY4 caller ev rec msg(n2w 2) /\ evaluate(Yfi,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\YiW caller(strlit "csnap"::YfT).
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp) ((Ev&Rec&_) &_)Run.
destruct(Ydi s t None _ _ Run)as(p&ls&rt&rv&fin&Entry&Body&Exit&_).
assert(At:reached Yit s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs&A&L&_).
pose proof(Yb6k s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Bind:YY4 entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YiDg entry fin rv ev rec m Bind Body)as(caller&last&z&Hit&B&RunO&End&Pre&RunP&Data&Snap&Names).
assert(Keys:YiW caller(strlit "csnap"::YfT)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(YiP entry),z,caller,last,rv.
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(YoH s(YiP entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yci s(YiP entry)_ _ _ _ _ _(Ya4 s(YiP entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(reached_trans _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data(conj(reached_trans _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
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
Import QgL Qb3 QZ QD4 QcN0 Qab QcNP QzS QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiDi(s en:S)anchor:Yj en=Yj s ->Yi9i en ->Ywv s anchor ->Ywv en anchor.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&sp&fp&_&_&_&Cm&_&_&_&_&Ms&Fs&Room&Sp&Fp) (bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&_&_&T&J&Floor&_&Addr&New&Sent&Read&_&_&_&Ptr&_).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite<-G,Sp in Ptr;injection Ptr as<-.
destruct(YoH s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te&Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold Yl;rewrite W;exact Addr.
- unfold Yl;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(Yci s en _ _ _ _ _ _(Ya4 s en bs tx anchor fence first Frame)R).
Qed.
End QcOR.
Module QcOS.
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
Import Qbff Qbfc Qhh QT QU QD4 QcOM QaF Qao Qah Qkg Qte QQ QcOQ Qac Qai QzQ QJ Qab QY QN QG QF9 Qar Qy3 Qxy QcN0 QCf QzS Q9G QcOR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiDj(a caller:S) :=exists b w,reached Yz a(nonce_tail false)b/\reached Yz a Yit w/\ FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\ FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\ (forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).
Import QZ.
Definition YiDk(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiDY watch a caller/\(track=true ->Yl caller ev 112=Yl a ev 112) /\ reached Yz a Yfi caller/\YY4 caller ev rec msg(n2w 2) /\ YiDj a caller/\(forall anchor,YiB0 a u anchor ->Ywv caller anchor) /\ Yi9i caller/\YZ caller/\qbb a ev rec caller/\Yi5 caller ev/\ evaluate(Yfi,caller)=(Some(panSem.Return rv),last) /\Yj u=Yj last/\ exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry/\ Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yj entry=Yj caller/\ evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\ reached Yz a Ynz ready/\Yj ready=Yj opened/\ YiW ready(strlit "csnap"::YfT) /\locals ready=locals caller/\ evaluate(Ynz,ready)=(Some(panSem.Return rv),last).
Definition YiDl:=YiDk false None.
Theorem YiDm track watch input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YiDZ track watch a u ev rec ->YiDk track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap(w&mid&Tracked&Slot&Rd&Iw&Fits&Index&Tagged& (b&Rb&Fb) &Call&End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDh w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)as(msg&en&z&caller&last&rv&Same&Seed&Kind0&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:Yi5 en ev)by(change(Yi5(Yj en)ev);rewrite Frame;exact Fits).
destruct(proj1(YiAt en)Seed)as(orig&Initial).
pose proof(YiAv orig input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit Initial Kind0 Names(YhJ a w en ev rec Frame Iw)Pre Fit)as(ForOrig&Room&_).
pose proof(proj2(YiAt caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:Yi4l en).
{ destruct Seed as(bs&pl&rows&n&bo&arr&tx&log&builder&m&fence&first&cm&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(Yi4m input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Base(YhJ a w en ev rec Frame Iw)Pre)as(Iz&Keep).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite DRun).
assert(Origin:YiDj a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&fp&_&_&_&_&_&_&_&_&_&Fp&_&_&FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,YiB0 a u anchor ->Ywv caller anchor).
{ intros anchor H.
pose proof(YiDi w en anchor Frame Seed(Tagged anchor H))as StartRows.
exact(proj1(YiAv anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(YhJ a w en ev rec Frame Iw)Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row&Saved).
pose proof(YiDi w en anchor Frame Seed Row)as StartRows.
destruct(YiAv anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(YhJ a w en ev rec Frame Iw)Pre Fit)as(Final&_&WordKeep).
split;[exact Final|rewrite WordKeep;unfold Yl;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(Yl(Yj en)ev 112=Yl a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(YZz input ctxt s0 k lower _ a caller D U P Root Visit Time) (conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C&_&_&Cm&Kind).
destruct(Ygh9 _ _ _ _ _ _ C Cm Kind Visit RunO)as(entry&opened&frame&ready&Ro&Msg&K&F&E&Rr&Fr&L&Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold YiW,Ya;rewrite L;exact Keys.
Qed.
Definition YiDn:=YiDm false None.
End QcOS.
Module QcOT.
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
Import Qbtb QZ Qhh QT Qa2 QU Qc5 QaF Qao Qkg QQ Qac QzQ QJ Qab Qaj Qm4 QcOS QN Qkl QF9 Qar QcN0 QCf QzS Q9G.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ QcOM.
Definition YiDo(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiDY watch a caller/\(track=true ->Yl caller ev 112=Yl a ev 112) /\ reached Yz a Yfi caller/\YY4 caller ev rec msg(n2w 2) /\ YiDj a caller/\(forall anchor,YiB0 a u anchor ->Ywv caller anchor) /\ Yi9i caller/\YZ caller/\qbb a ev rec caller/\Yi5 caller ev/\ evaluate(Yfi,caller)=(Some(panSem.Return rv),last) /\Yj u=Yj last/\ exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry/\ Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yj entry=Yj caller/\ evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\ reached Yz a Ynz ready/\Yj ready=Yj opened/\ YiW ready(strlit "csnap"::YfT) /\locals ready=locals caller/\ evaluate(Ynz,ready)=(Some(panSem.Return rv),last) /\ exists sp child cr mark mark2 entry0 final out,FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec/\ frame=ValWord child/\YH child/\w2n child+280<=w2n sp/\ FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\ Ya ready(strlit "child_mark")mark/\Ya ready(strlit "child_mem_mark")mark2/\ reached Yz a(Yh guestFn_frame_start)entry0/\mapped entry0/\ globals entry0=globals opened/\(forall addr,~YKi cr addr ->memory entry0 addr=memory opened addr) /\ Yjk entry0 cr ev rec(n2w 2)msg/\ Yl entry0 cr 48=panSem.Word mark/\Yl entry0 cr 56=panSem.Word mark2/\ evaluate(Yh guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\ Yx u=Yx final.
Theorem YiDp track watch(a u:S)ev rec:mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiDk track watch a u ev rec ->YiDo track watch a u ev rec.
Proof.
intros Ma Fe Gap(msg&caller&last&rv&Tracked&Slot&Visit&Bind&Origin&Tagged&Launch&Arena&Q&Room&Run&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C&Ev&Prev&_).
destruct Arena as(hp&fp&sp& (_&Fe0&Se0) &_&_&Floor&Low&_).
destruct(Yfq caller ev rec(proj1(proj1 Q)))as(top&H&_&Le).
rewrite Se0 in H;injection H as<-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite<-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(Y7T en opened ev fp sp frame(proj1 Me)Ev Fe0 Se0 Floor Low ltac:(lia)Fe Open)as(child& -> &Fr&End&_).
destruct(Y5A en opened ev rec(n2w 2)msg _(proj1 Me)Ev Prev K M Open)as(c&cr& [= <-] &_&Cur&OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:Yjk ready cr ev rec(n2w 2)msg)by(change(Yjk(Yj ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(Yh9e Yz a ready last cr ev rec(n2w 2)msg mark mark2 rv After(path_mapped _ _ _ _ Ma After)CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&A&B&Body&Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(Yx(Yj u)=Yx final);rewrite Exit;exact Fin.
Qed.
Definition YiDq:=YiDp false None.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QcNO QgL Qbg6 QdA QFl QZ QU Quh QcN0 QN Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDr(s en:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yl en msg off=Yl s msg off) ->Ya s(strlit "cm")msg ->Yi9i s ->YgiK en msg/\exists key,YiAn en msg key.
Proof.
intros Frame J Cells Cm(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&m&recipient&sender&sp&fp& (R&Ix&Fld&Links) &Log&Mark&Name&Recv&B&Send&A&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
pose proof(Ysm s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,Yct bs tx anchor fence first s key ->Yct bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yci s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxh s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(Yci s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(Yxh s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient(or_intror B)))))).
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import ListNotations.
Import Qc16 Qc0p Qy3 Qc10 QZ QU Qxy QaF Qaa Qao QaG QbE QzQ QJ QaV Qab Qbu QcOS QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDs(start d t s last:S)ev(rec:word 64)child cr sp fp rv lower:reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,t) ->lower<=clock t ->reached Yz d Yfi s ->evaluate(Yfi,s)=(Some(panSem.Return rv),last) ->Yj t=Yj last ->YiDj d s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yl t cr 48=panSem.Word sp ->Yl t cr 56=panSem.Word fp -> (forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YhMv t child cr ->YhND start d t ev lower.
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
- exists(nonce_tail false),b,Yfi,s,last,rv.
pose proof(YaP _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj(or_intror eq_refl)(conj Rb(conj(N.le_trans _ _ _ Time(Cut _ _ Rb)) (conj(or_intror eq_refl)(conj Visit(conj Call(conj(N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last)_)))))))).
assert(Mark:Y8(memory t)cr 56=fp)by(change(theWord(Yl t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory s)ev i).
{ intros i Bound;unfold Y8;rewrite Upper;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhMZ;rewrite !Fields by lia;auto.
- split.
+refine(YhNC start d t t cr _ _ _(reached_root _ _)Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists Yit,w,Yfxf;refine(conj(reached_trans _ _ _ _ _ _ Root Rw)(conj _(conj(Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import ListNotations.
Import QJm Qc1b Qbg7 Qbg6 QZ QT Qag Qa2 QU QcOU Qgz Qhw Qcl Qc5 QaF Qaa QaiZ QbK Qao Qje Qbj QaG QbE Qah QbJ Qkg QQ QbM Qjv QgM Qxz Qp2 Qac Qai QzQ QJ Qpz QcOT Qju Qk6 QY QN QG QdS QwY Qae Qar QgL QcOV Qc10 Qc16 Qab QCf QcNQ QcNO QcNP QzS Q9G Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDt track watch input ctxt s0 k lower(d t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz d ->mapped d ->YH ev ->w2n rec+104<=w2n ev ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Yz,d)=(None,t) ->YiDo track watch d t ev rec -> (track=true ->Yl t ev 112=Yl d ev 112) /\ (forall anchor,watch=Some anchor ->Yl t anchor 32=Yl d anchor 32) /\ YhND(set_clock k s0)d t ev lower/\Yei d t ev rec/\ (exists caller,reached Yz d Yfi caller/\qbb d ev rec caller/\Yi5 caller ev/\ (forall i,i<280 ->Yl t ev i=Yl caller ev i)) /\ YiB2 d t/\exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjk t cr ev rec(n2w 2)msg/\Yae t child.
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
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen;auto).
pose proof P as(_&Fe&Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:Yq6 en)by(exists rec;now rewrite Gen).
assert(Em:empty_word en).
{ destruct Q as((((_&_&Emp&_) &_) &_) &_);unfold empty_word;rewrite Gen;exact Emp. }
pose proof(YHC en opened ev msg fp msg _(ValWord child)Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr0& [= <-] &Act&Cur0&Bottom&Gap&Placed&_).
rewrite Cur in Cur0;injection Cur0 as<-.
destruct(YVs en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 2)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl s msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(Registered:forall key,List.In key Yzf ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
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
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen;reflexivity. }
pose proof(YiDr s entry msg hp TableFrame Journal(fun i I=>Fields i ltac:(lia))Cm Launch)as Seeds.
destruct Seeds as(Rows&key&Seed).
assert(Paid:YzG entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(YfRZ en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YgiP input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef&CurF&Watch&_&Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite Yo in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold Yl;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,Ywv s anchor -> (exists bs tx fence first,Ycj t bs tx anchor fence first key) /\Yl t anchor 32=Yl s anchor 32).
{ intros anchor AtLaunch.
pose proof(YiAs s msg anchor Cm AtLaunch)as StartRows.
pose proof(YiAp s entry msg anchor hp TableFrame Journal(fun i I=>Fields i ltac:(lia))StartRows)as RowsAtEntry.
pose proof(YiAq input ctxt s0 k lower d t entry final child cr msg key out anchor D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr(proj1(proj2 Paid)) (proj2(proj2 Paid))RowsAtEntry(proj1 Seed)Body Final)as(Key&WordKeep).
split;[exact Key|exact(eq_trans WordKeep(YiAr s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row&Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YhMy input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out D Init(reached_trans _ _ _ _ _ _ Root Ro)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Gentry Keep(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr(or_intror Paid)U Pairs(N.le_trans _ _ _ Time Cl)Body)as Bank.
unfold Ya in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&saved&_&_&_&_&_&_&_&_&_&Mk&_&_&Fm).
unfold Ya in Mk;rewrite W2 in Mk;injection Mk as<-.
refine(YiDs _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0(proj2 Q)Fm W1 W2 _ _ _ Upper(YhMx final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y7i child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell48.
- unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y7i child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell56. }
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
{ unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y7i child cr cr 16 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(Yl t child 112=panSem.Word msg).
unfold Yl;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yo by lia;lia).
split.
- unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y7i child cr cr 40 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+unfold Yl;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,Yo in High by lia;lia].
+split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor(Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i I Ne;unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y7i child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yjk;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by lia;lia.
- destruct(YdZX en opened ev(n2w 2)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yae entry child).
{ refine(Yjs opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YnG in I;apply Above;rewrite Yo by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yee final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(YhNx input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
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
Import QcLM Qbw Qlz QbcC QFV QUx QgL QwQ QGM QdA Qb3 Qez QT QU QcLb Qky QcMf QcN6 QcN3 QcMb QcMk Qb3b Qan QaF Qaa Qao QaG Quh Qgo Qsr QQ QbM Qa9 Qbd Qac QxL QXn Qai QJ Q9G QY QN Qdf QG Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Definition YiDu msg(d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,w2n YG<=w2n bs/\Yd7 s bs pl rows n bo arr tx log builder msg fence first/\ Ycj s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yal bs tx/\YH ev/\YF s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma YiDv msg(d s t:S)ev:YiDu msg d s ->YF s ev ->gas_step s t ev ->Y1D s t ->YiDu msg d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi5f s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC3 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YTX s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymo bs tx msg fence first s t sender Pass Key).
+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Ysm s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma YiDw msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDu msg d s ->QJ.entry_call s(strlit "is_account_alive")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->YiDu msg d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4v input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yci en z bs tx msg fence first ca Pass(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yci z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y77 en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymo bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya4 z q _ _ _ _ _ eq_refl X(Pass X(Ya4 s en _ _ _ _ _ eq_refl X R))).
- refine(Yef z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9u input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr(Yef s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma YiDx msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDu msg d s ->QJ.entry_call s(strlit "account_deployable")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,YI8(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi94 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9o input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yef s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qlz.Yfm s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yef z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YTX s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ymo bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiDy msg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->YiDu msg a s) ->exists child,YI8 t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8z en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYU,YgYY in E,Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3x _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDw msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9D ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDv msg a q x ev Post Active Gas Names)as X.
unfold YHi in PathX,Reach.
destruct(Ye3x _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3b.YUv _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDx msg input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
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
Import QjI Qbw QW6 QUx QgL QSS Qbe9 QbgF QdA Qb3 Qkp QZ QT QU Qky QcLx Q2E QDt QcN8 QcLv QcMc QcMW Qxy Q8q QcMX Q5Y QkJ QlD Qan Qcl QaF Qaa Qao QQM QEJ QaG Qah Quh Qgo Qkg Qsr QsF QQ QbM Qa9 Qac QxL QTM QSp QXn Qai Qbm QJ Qab Qaj Q9G QcOX Qbu QY QN Qdf QG Qae Qbs Qp7 Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YiDz msg(a s:S)ev:=exists bs pl rows n bo arr tx log builder fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\Ykx s msg 152/\ Ya s(strlit "contract_address")ca/\Ycj s bs tx msg fence first ca/\ Yd7 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma YiE0 msg(a s t:S)ev:mapped s ->YiDz msg a s ev ->evaluate(YuG,s)=(None,t) ->YiDu msg a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y9P s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi58 s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(YiA4 s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ymo bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
Theorem YiE1 input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YK3 a h ev bs tx msg fence first ->reached YbU h Yhs w ->Yi5A w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Ykx h msg 152 ->YiDz msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygil h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8d h x ev Fr Clear)as Outer.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Yct bs tx msg fence first c addr).
{ refine(Ymo bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya4 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6N input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5B w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Ykx w msg 152).
{ apply(Y6Z z w msg Frame);apply Linked;apply(Y6Z x c msg eq_refl).
refine(Yi65 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yt1 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8e Yi8g warming_closed YbU warming_spine h w Yhs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yeja(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yci z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame) (Yci c z bs tx msg fence first ca Move(Yci x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl) (YTX h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMB c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymo bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yn x hp);unfold Yn;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Ysm h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yef z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi43 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(Y1f input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yl(Yj w)ev 168=Yl(Yj w)msg 152);rewrite Frame.
change(Yl z ev 168=Yl z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yl z ev 168=Yl x msg 152).
assert(MsgX:Yl x msg 152=Yl h msg 152).
{ unfold Yl;apply Writes;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YKd input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yl;apply Keep;intros i In E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Definition YiE2(a u:S)msg:=forall(second:bool)e h ev rec w last,reached Yz a(YfG second)e ->Yj e=Yj a ->reached(YfG second)e Yc4 h ->qbb a ev rec h ->reached Yc4 h Yit w ->evaluate(Yc4,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yj u=Yj last ->forall en,reached(YfG second)e YbU en ->reached YbU en Yc4 h ->exists owner bs tx fence first ca,YK3 a en owner bs tx msg fence first/\ Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca/\Ykx en msg 152.
Theorem YiE3 input ctxt s0 k lower(a u:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YiE2 a u msg ->YiB0 a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
change(reached(YfG second)e Yc4 h)in AtH.
destruct(Yi90 second e h(proj1 Me)AtH)as(en&Entry&Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)as(owner&bs&tx&fence&first&ca&Tables&Addr&K&Link).
assert(Warm:forall b s,reached YbU en Yhs b ->evaluate(YuG,b)=(None,s) ->YiDu msg a s).
{ intros b s Hit Body.
pose proof(proj2(YiE1 input ctxt s0 k lower a u en b owner bs tx msg fence first D U P Site Gc Run Low Men Tables Hit)ca Addr K Link)as Index.
exact(YiE0 msg a b s owner(path_mapped _ _ _ _ Men Hit)Index Body). }
destruct(YiDy msg input ctxt s0 k lower a u en h Yc4 D U P Site Gc Run Low Men Path(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact Contract.
Qed.
End QcOY.
Module QcOZ.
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
Import QjI QbYM QFG Qbhx QT QU Qan Qah Qm2 Qgo QQ QbM Qac Qai QJ QnN QY Qbi QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiE4 {F}(s:state 64 F)bs tx key:=YcG bs key \/ (Yfr s tx 8 20 key/\Yfr s bs 72 20 key).
Theorem YiE5 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiE4 s bs tx key ->Ya s(strlit "addr")key ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YHz bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yem s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygr s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YgQC input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(YHz bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(YgQ7 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y4y bs pl rows n bo arr tx log builder msg fence first s u v A(YgQ7 bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y4y bs pl rows n bo arr tx log builder msg fence first s u v A(YgQ8 bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Y4y bs pl rows n bo arr tx log builder msg fence first s en last A(Ygnc input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key(YoN s en tx 8 20 key Fr TxKey) (YoN s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QcOZ.
Module QcOa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QbYM QuQ QbON QdA QKN QyV Qb0 QZ QT QU Qod QbW Qan QaF Qao QaG Qfo QbE Qgo QaU Qpx QsF QEa QQ Qac QUF QY5 QTM Qai Qaq QJ Qab QcOZ QnN QY QaK QN QG Qak Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiE6 input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd7 x bs pl rows n bo arr tx log builder msg fence first -> (YiE4 x bs tx key \/Yem x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yi1 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(Ygr en bs tx key(proj2(proj2 Ien)) (YB3 x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(proj1(proj2(YgQC input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Tx Bl Arg(proj1 Ien)))). }
assert(Q:YiE4 en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoN x en _ _ _ _ eq_refl Tx)(YoN x en _ _ _ _ eq_refl Bl)). }
destruct(YiE5 input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien)as(_&Kept&_).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yis(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiE7 input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeI op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd7 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ YfyU ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Yct bs tx msg fence first x addr) ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5t op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiE6 input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiE8 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeI op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YTc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8J input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ys8 a u e x z Yb5 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiE7 input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YMa op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a x addr Reg Key)).
Qed.
End QcOa.
Module QcOb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB3 Qbfx QdA QT QcLu QcLt QcM3 Qan QaF Qao Qcr Q49 Qbn QsF QQ Qa9 Qac QxL QcNw QTM QXn Qai QJ QcOF QcOD QRh QcOa QY QN QG Qp7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiE9 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->QcM3.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhyt e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(YiD6 msg 32 start e pre e d ev rec r(or_intror(Yhyv e msg Msg))C Root M Fr Gap _(YiD4 e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiCN input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi62 start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(Ys8 a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi61 start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YC3 e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YMa 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymo bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(Yghn e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiE6 input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOb.
Module QcOc.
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
Import QdA QZ QcND QcNA QcLv Qaw QbW QkJ Qan QaF Qao QbE Qah Qzy Qgo QbEx QbEy Qcr Qsr Qqh QQ Qac Qai QJ Qab Qaj Q9G QcOY QY QN Qdf QG QdJ Qkh Qa0 Qar QB3 Qky Q2E QgL QU Qbn QcOb QcOD Qp7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiEA input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yae a ev ->YZ a ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Yl a ev 168=Yl a msg 152 ->Ykx a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->forall d e,reached Yz a(YfG d)e ->Yj e=Yj a -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfG d)e YbU en ->YK3 a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca/\Ykx en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yef a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YiE9 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(YiAH input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAB input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y6Z a e msg Ea Init))))].
Qed.
Lemma YiEB input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yae a ev ->YZ a ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Yl a ev 168=Yl a msg 152 ->Ykx a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->YiB0 a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(YiE3 input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(YiEA input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea)en AtG)as(Seed&ca&Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QgL Qyp QU Qky Q2E Qxy QbW QkJ QaF QaG QQ Qac Qai QJ Q9G QcOX QzS QcOY QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiEC input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YK3 a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycj en bs tx msg fence first ca ->Ykx en msg 152 ->reached YbU en Yc4 h ->YaB h ev rec ->reached Yc4 h Yit w ->evaluate(Yc4,h)=(r,t) ->Yq7 r ->Ywv w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached YbU en Yhs w ->YiDz msg a w ev).
{ intros w0 At;exact(proj2(YiE1 input ctxt s0 k lower a u en w0 ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbU en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YI8 h child msg).
{ intros branch h0 At Kind;refine(YiDy msg input ctxt s0 k lower a u en h0 branch D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YiE0 msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child&Packet).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1 Stack))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
exact(YiAy msg input ctxt s0 k lower a u h w t ev rec r D U P Site(reached_trans _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow).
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qbw Qbc QUx QgL Qb3 Qbhx QZ QT QU Qky QcLg Q9p Q5Y Qod QaF Qao Qbo Qsr QsF QQ Qac Qai Qkm Qaq QJ Q9f QcOY QfM Qfn QnN QjN QY Q3H QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiED msg(a s:S)ev:YiDz msg a s ev ->Yi5D s ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9(split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.
Lemma YiEE msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiDz msg a s ev ->YN site(strlit "is_account_alive")args ->YhW(before_mark gc_m2 Yhs)s(Y2f msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi52 input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site R DRun Low M Fr Gap Here(Yi5I s ev M(YiED msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YfU _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(YiE0 msg a s w ev M Seed Warm)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlY en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx&Bl).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
cbn[Yh body guestFn_is_account_alive]in V,Body.
destruct(Yff _ _ _ _ _ _ _ _ _ _ V Body)as(values&b&l&ty&val&mid&last&Eval&Lk&AtB&Read&Tail&Post&Frame&ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:Ya en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as<-.
assert(Fo:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=Yi)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(Ygnc input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first D AtB U P Read Tm Floor ca(YoN en y _ _ _ _ eq_refl Tx) (YoN en y _ _ _ _ eq_refl Bl)eq_refl(YTo en y _ _ _ _ _ _ _ _ _ _ _ _(proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(YI _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check sx last _(proj1 My)Post)as Data.
unfold Yl;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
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
Import HostMemory.
Import extra.
Import QBC Qql QZ QT Qky Q5e QcLR Qxy QcLT QkX Qaw QaF Qao Qbo Qah QaU Qkg QQ QfO Qac Qai Qgv Qaq QJ QcOL QcOJ Q9f QfM QY QN SiteTracker QG Qn2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiEF msg input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->w2n(msg+n2w 32)%w+8<=scratchStart ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(Y2f msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4T input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
rewrite<-Fits;unfold Yl;apply Outside;left;lia.
Qed.
Theorem YiEG msg input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->YiDK msg 32 en o ev rec -> (forall h,reached YbU en Yc4 h ->forall site args,YN site(strlit "increment_nonce")args ->YhW(before_mark Yto Yc4)h(Y2f msg 32 h o ev rec)site(strlit "increment_nonce")args) ->qbb o ev rec en ->evaluate(YbU,en)=(r,t) ->Yah r ->Y2f msg 32 en o ev rec t \/YiDT msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap(or_intror Below) (YiDN msg 32 en o ev rec Me Fr Gap(or_intror Below)t r Writers Init Run Flow)_ Flow).
intros h At site f args Name Here;unfold YUY,YRq in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(YiEF msg input ctxt s0 k lower a u h o ev rec Yto Yc4 site args D U P Site(reached_trans _ _ _ _ _ _ R At)Body Low Below Fr Gap Here).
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
Import Qbw QbcC QUx QgL Qb3 QT Qky QcLf QcMf QcLr QcLq Q9p Q5Y QaF Qao Qbo Qsr QsF QQ QbM QfO Qac Qai Qkm Qaq QJ QcOe QcOX Q9f QcOY QfM QjN QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiEH msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiDz msg a s ev ->YN site(strlit "account_deployable")args ->YhW(before_mark gc_m2 Yhs)s(Y2f msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi50 input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site R DRun Low M Fr Gap Here(Yi5q input ctxt s0 k lower a u s ev D U P Site R DRun Low M(YiED msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYU,YgYY in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(YiDw msg input ctxt s0 k lower a w fin b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (YiE0 msg a s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
pose proof Post as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&f0&i0&ca0&sender0&child&sp0&_&_&_&_&_&_&Active&_).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5p child q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiDv msg a q x child Post Active G Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&owner&sp&Floor&Ix&Created&K&Order&Owner&Ev&Sp&SpLow&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Ya4 x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(Yi93 input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Ev Sp SpLow Floor Order Addr(Yci x en bs tx msg fence first ca Enter Created) (YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QcOg.
Module QcOh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QW6 QbgF QdA QT Qky QcLO QcMW QcMZ Q9q QaF Qbo QsF QQ Qac QxL QXn Qai Qaq QJ Q9f QcOa QfM QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiEI input ctxt s0 k lower(a u h o:S)ev rec bs tx msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y8q h ev bs tx msg fence first ->YN site(strlit "get_account")args ->YhW(before_mark gc_m1 YbU)h(Y2f msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&_)Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split.
{ refine(Yi4I input ctxt s0 k lower a u h o ev rec gc_m1 YbU site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite<-Slot.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi8c h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygil h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8d h x ev Fr Clear)as Outer.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ys8 a u h x z gc_m1 YbU site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
exact(YiE6 input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr Decl U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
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
Import Qbw QZ QT Qky Q5Y Qaa Qbo QsF QQ Qbm Qkm Qaq Q9f QcOY QfM QjN Q3H QN Qat Qau SiteTracker Qbmx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma creation_warm_word a(s o:S)ev rec site args msg:mapped s ->w2n rec+104<=w2n ev ->YiDz msg a s ev ->YN site(strlit "warm_address")args ->YhW(before_mark gc_m2 Yhs)s(Y2f msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fe&Ev&Link&Tr&K&Key&I&_)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi5C s o ev rec site args M Fe Gap(Yi5B s ev bs pl rows n bo arr tx log builder msg fence first(proj1 I)Link)Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YXT)s site x)in Route.
assert(E:x=s).
{ destruct(YeE _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeOB _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4W en z ex(proj1 M)Body). }
pose proof(YTo s en _ _ _ _ _ _ _ _ _ _ _ _(proj1 I)eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yl s msg 152=Word(Yq peer))in Slot.
assert(S168:Yl en ev 168=Word(Yq peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo&Span&Top).
assert(Away:Yav(fun c len=>c=fence/\len=w2n first-w2n fence)peer).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(YgxA en z ev hp peer addr rv fence(w2n first-w2n fence)M Ev(conj(Ycn en ev 168 M Fe ltac:(lia)eq_refl)S168)Addr(proj1(proj1 Gr _ Member))Hp Lim Body Lo Span Top(proj1(YfK _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia.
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
Import QgL QU Qky Q5e Q2E Qxy Q9q QkJ QaF Qbo QaU Qkg QQ Qac Qai Qaq QJ Q9G QcOe QcOf QcOg QcOL QcOh QcOi QcOX Q9f QRh QcOY QfM QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiEJ(en o:S)ev rec msg:=forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Yto Yc4) ->reached YbU en branch h ->(exists child,YI8 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhW root h(Y2f msg 32 h o ev rec)site(strlit "increment_nonce")args.
Theorem YiEK input ctxt s0 k lower(a u en o t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YK3 a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycj en bs tx msg fence first ca ->Ykx en msg 152 ->YiEJ en o ev rec msg ->qbb o ev rec en ->evaluate(YbU,en)=(r,t) ->Yah r ->Y2f msg 32 en o ev rec t \/YiDT msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y8q en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10(split;[assumption|]);exact Aa. }
assert(Root:Yhyt en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached YbU en Yhs w ->YiDz msg a w ev).
{ intros w At;exact(proj2(YiE1 input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbU en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YI8 h child msg).
{ intros branch h At Kind;refine(YiDy msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiE0 msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(YiEG msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap(Yhyv en msg Root)_ _ Init Run Flow).
2:{ intros h At;exact(Nonce Yc4 h _(or_intror(conj eq_refl eq_refl))At(Contract _ _ At(or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold Y1e in Name;apply bool_decide_spec in Name;subst f.
exact(YiEI input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold YRq in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At(Contract _ _ At(or_introl eq_refl))site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rw.
unfold YPy in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap(Ready w At)Here).
+apply bool_decide_spec in A;subst f.
exact(YiEE msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
+apply bool_decide_spec in B;subst f.
exact(YiEH msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
Qed.
End QcOj.
Module QcOk.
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
Import Qbw QW6 QgL QdA Qb3 QZ QT Qky QAO QcLP QcMg QIQ Qxy QaF Qaa Qao Qte QsF QQ QbM QfO Qac Qai QJ Q9G QcOj QY QN Qat Qdf SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiEL input ctxt s0 k lower(a u en o:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YiEJ en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At(child&Packet)site args Here x p ls rt r z Route(Bank&Slot)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YPs x site _ args p ls rt Here Enter)).
- exact(proj2(Ys8 a u h x z Yto Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi95 h x child hit site args Mh Act L Here)as(Gas&Names& ->).
all:destruct(YiAw h x child msg Packet Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Owner&Active&Tables&Sender&Key&J&Floor&_);destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QW6.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdA.Yct bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yci x c _ _ _ _ _ _(Qb3.Ya4 x c _ _ _ _ _ eq_refl)Created));split.
all:try solve[refine(Yi4O input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Yqe o x c ev rec eq_refl Bank));right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all:rewrite<-Slot;unfold Yl;refine(proj1(Yi9f input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time)_ _);destruct(proj1 Tables)as(hp&_&_&_&_&_&_&_&_&_&Fit&_);unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia.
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
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QB3 QXM QgL QZ QU Qky Q2E QVm Qxy QkJ QaF Qao QFI QaU QRN Qbn Qkg Qte QQ Qbd Qac Qai QJ Qab QcOk QcOj Q9f QcOD QRh QY QN QG Qkj Qp7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiEM d(e t:S)ev rec msg(r:option(result 64)):=exists en h z w last v mid,reached(YfG d)e YbU en/\reached YbU en Yc4 h/\ qbb e ev rec h/\Yj t=Yj z/\evaluate(Yc4,h)=(mid,z) /\ reached Yc4 h Yit w/\Y2f msg 32 e e ev rec w/\ evaluate(Yit,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/ (v=r/\mid=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Theorem YiEN input ctxt s0 k lower(a u e t:S)d ev rec r bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) -> (forall en,reached(YfG d)e YbU en ->YK3 a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca/\Ykx en msg 152) ->evaluate(YfG d,e)=(r,t) ->Yah r ->Yl t msg 32=Yl e msg 32 \/YiEM d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in*.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Saved).
assert(Q:qbb e ev rec en)by exact(Yqe e pre en ev rec(eq_sym Data)(conj Banks Buffer)).
assert(Msg:Yl en msg 32=Yl e msg 32).
{ unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>YiEK input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link(YiEL input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap)Q)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(_&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;unfold Yl;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_&Bad)|(E&_)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVm.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;pose proof(YhJ e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call Men).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(YWE post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls&_&Words&Apart&_).
unfold Yl;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yf8w _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+destruct Cases as[(-> &Eq)|(_&err&Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4N post w _ Hs Tail)as(ret& ->).
assert(Final:Yj t=Yj mid).
{ rewrite Back,(QFI.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QcOl.
Module QcOm.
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
Import QbfP QlV QZ QT QU QD4 QcLY Qxy QaF Qao QQ Qac Qai QJ Qab QY QN QG QzS QcLZ Qat Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiEO msg input ctxt s0 k lower(a u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YgM s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->Yi4p s msg ->Ya s(strlit "kind")(n2w 2) -> (forall m,Ya s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->evaluate(YgM,s)=(None,z) ->Yl z msg 32=Yl s msg 32.
Proof.
intros D start U P Root Rd Body Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Kind Sp Pre.
pose proof(proj1(YiAu bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Rd Body Cut M T J Floor Cm Cell K Kind(Sp m Cm)Pre))as Words.
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound&_).
pose proof(w2n_lt hp);unfold Yl;apply Words;unfold YC;rewrite Yo by lia;lia.
Qed.
Lemma YiEP msg input ctxt s0 k lower(a u w last:S)ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped w ->Ywv w msg ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yl last msg 32=Yl w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_&_&_&_&_&Sp&_)Run.
assert(Seed:Yi4p w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4q msg w last ex(proj1 Mw)Seed Run)as(s&z& (Ready&Kind&Name) &At&Frame&Pre&Data).
assert(Sp0:forall x,Ya s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold Ya in H;rewrite Name,Cm in H;injection H as<-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(YiEO msg input ctxt s0 k lower a u s z D U P Root(reached_trans _ _ _ _ _ _ Rd At)Body Cut(path_mapped _ _ _ _ Mw At)Ready Kind Sp0 Pre)as Saved.
unfold Yl in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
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
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QB3 QgL QZ QT QU Qky QbF9 Q2E Qxy Qf6 QbW QkJ QaF Qao Qfo Qah Qbn Qkg QQ Qbd Qac Qai Qaz QJ Qab Qaj QcOd QcON QcOl Qsc QcOm Q9f QcOD QRh QgH QY QN QG Qap QfN Qp7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiEQ d(e t:S)ev rec msg:=exists h z w last,reached(YfG d)e Yc4 h/\qbb e ev rec h/\Yj t=Yj z/\ evaluate(Yc4,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached Yc4 h Yit w/\ Y2f msg 32 e e ev rec w/\evaluate(Yit,w)=(None,last) /\Yj t=Yj last.
Lemma YiER input ctxt s0 k lower(a u:S)op ev rec bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->w2n(msg+n2w 32)%w+8<=scratchStart -> (forall(d:bool)e,op=(if d then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec/\ (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfG d)e YbU en ->YK3 a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca/\Ykx en msg 152) /\ (YiEQ d e u ev rec msg ->Yl u msg 32=Yl a msg 32)) ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfG d)by(rewrite Kind;destruct d;reflexivity).
pose proof(YiG Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(YWE a ev rec _ Fe Gap Sx Below)as(_&Hand&_).
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfYC _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&Normal).
assert(Back:Yj(set_locals(locals a)z)=Yj t')by exact HEnd.
destruct(YiEN input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Below Setup Sender HRun Logic.I)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw&Start&Test&End&Cases)].
+unfold Yl in Eq|-*;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq, (f_equal(@memory 64 _)En:memory h=memory a);reflexivity.
+destruct Cases as[(-> & -> &_)|(_&_&err&Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(reached_trans _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfYD _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDe input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&_).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yl z msg 32=Yl a msg 32).
{ change(Yl(Yj z)msg 32=Yl(Yj a)msg 32);change(Yj h=Yj a)in En;rewrite HEnd,<-En.
destruct(YiEN input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low Mh Fe Gap Below Setup Sender HRun eq_refl)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw& (Bank&Saved) &Test&End&Cases)].
- exact Eq.
- destruct Cases as[(_&_&val&Bad)|(-> & -> &_)];[discriminate Bad|].
destruct(Sender en Path)as(Seed&ca&Arg&Key&Link).
pose proof(reached_trans _ _ _ _ _ _ AtH Path)as R.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R At)Bw)as Visit.
pose proof(YiEC input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca D U P Root R Call Low(path_mapped _ _ _ _ Mh Path)Gap Seed Arg Key Link At(proj1(proj1 Bh))Bw Hit(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(YiEP msg input ctxt s0 k lower a u w last exn D U P Root Visit Call Low(path_mapped _ _ _ _ M Visit)Rows Test)Saved). }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeA t' z ev rec MGz St)as Sz.
pose proof(YI _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOn.
Module QcOo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgK BBCopy Qab QcI QZ QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QbE Qah Qbq QaR QQ QbM QaH Qkr Qac Qai Qaz QJ QY QN QCW QG Qap Qar.
Import QcOM QhZ QzS Q9G QcOS QcOT QcOW Qkg QgR Qb0 Qcl Qan Qgo QdA QcOc QcOn QRh QcMw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiES input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->forall bs pl rows n bo arr tx log builder msg fence first,YmQ bs pl rows n bo arr tx log builder msg fence first a ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ybh a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiDc input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&Ix0&_&_&_&Fields&Rows).
pose proof(proj1 Ix0)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof(proj1 Ix)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as<-.
assert(Link:Yl a ev 168=Yl a msg 152).
{ rewrite !Ybt,(proj1 Links);reflexivity. }
pose proof(Yi9Q a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:Yhyt a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix)Floor)).
refine(YiER input ctxt s0 k lower a u(w2n op)ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex(Yhyv a msg Root)_).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
destruct(YiEA input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup&Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yl e msg 32=Yl a msg 32)by(unfold Yl;now rewrite Mem).
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiB0 a u anchor ->Ywv w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAz anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Contract:YiB0 a u msg).
{ exact(YiEB input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:YiDZ false(Some msg)a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as<-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDm false(Some msg)input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDp false(Some msg)a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(YiDt false(Some msg)input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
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
Import SourceSemantics Parameters.
Import QuQ Qez QT Qag QbW QQM QQ Qai Qci QJ Qaj QN Qkl QG Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiET(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.
Lemma YiEU(start s:S)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_get_account)s ->lower<=clock s ->YZ s.
Proof.
intros M B U P Site Time.
refine(Yli YiET start s(Yh guestFn_get_account)lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.
Lemma YiEV {F} op(h pre:state 64 F): (op=241 \/op=242) ->mapped h ->evaluate(YeI op,h)=(None,pre) ->FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(Yap _ _(proj2(proj1 journal_globals_fixed)) (YeI op,h) (proj1 M)_ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
Local Opaque evaluate guestAst Yi.
Lemma YiEW(s t pre:S)ev rec rv:mapped s ->YZ s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->Yx pre=Yx t ->YaB pre ev rec ->w2n rec+104<=w2n ev ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M(hp&fp&sp& (_&_&Sp) &_)Run Data Ex Gap.
destruct(Yfq pre ev rec Ex)as(p0&Ptr&_&Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(YMB s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as<-.
exists sp;split;[exact Sp|lia].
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
Import SourceSemantics Parameters.
Import Qbc QuQ QKN QjP QT QbJU QsF QaM QQ QbM Qa7W Qac Qaq QJ Qaj QN Qak.
Open Scope N_scope.
Import ListNotations.
Lemma YiEX op:(op=241 \/op=242) ->exists sh args tail,prefix_target sender_site[] (YeI op)=Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\ arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with|- context[prefix_target sender_site nil(YeI ?op)] =>let t:=eval vm_compute in(prefix_target sender_site nil(YeI op))in lazymatch t with Some(DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst Yi.
Lemma YiEY {F} op(h pre:state 64 F): (op=241 \/op=242) ->mapped h ->evaluate(YeI op,h)=(None,pre) ->exists site x args ls rt rv z,reached(YeI op)h site x/\sender_site site=true/\YN site(strlit "get_account")args/\ QJ.entry_call x(strlit "get_account")args(Yh guestFn_get_account)ls rt/\ evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\ Yx pre=Yx z/\memaddrs pre=memaddrs z/\be pre=be z/\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(YiEX op Op)as(sh&args&tail&Target&Read).
destruct(YbAx _ _ _ _ Target _ _ _ _(reached_root _ h)Run)as(x&last&Path&At&_&Whole).
destruct(Ykp _ _ _ _ _ Path _ _ Whole)as(fin&Back&Frame).
rewrite Run in Back;injection Back as<-.
destruct(Yfjo _ _ _ _ _ _ _ Whole)as(b&ls&rt&rv&z&next&Entry&Call&Edge&Tail&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs&_&Lookup&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(YdD _(Yb3 12)_ Read _ _ _(proj1 Mt)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
pose proof(reached_child _ _ _ _ _ _ At(YPs x(DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account")args _ ls rt(conj eq_refl eq_refl)Entry))as Hit.
exists(DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal(@Yx F)Frame)Data)(conj(eq_trans(f_equal(@memaddrs 64 F)Frame)D) (conj(eq_trans(f_equal(@be 64 F)Frame)B)_))).
exact(Ya8 _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End QcOq.
Module QcOr.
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
Import QjI QdA QT QU QcLx Qan Qao Qgo Qa9 QcMI QTM QSp Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiEZ input ctxt s0 k lower(s t:S)ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Yct bs tx msg fence first s addr ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Y0G s t ev bs tx msg fence first/\Yd7 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:YHx true s tx addr).
{ destruct(Yxg bs tx msg fence first s addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr s bs tx addr(proj2(proj2 Ix))(Yi5r s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo&_);change(scratchStart<=w2n ev)in Lo.
exact(YKd input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first D Site(proj1 Ix)addr Phase Arg Sp ltac:(lia)ltac:(lia)U P Run Time). }
destruct(Yi6N input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret D Site U P Ix Arg Key Floor Order Run Time)as(Move&Post&Cells&_).
refine(conj(conj(conj(Cells 32 ltac:(lia))High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End QcOr.
Module QcOs.
Import QcOH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QuQ QyV QBj QZ QT Qao Qb9 Qfo QVd QDc Qbn QsY QbO1 Qqh QAe QQ Qjy Qff Qac Q3F Qaq QJ QbD QcOD QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YiEa op:=if(op=?241)%N then YFj else cc_bnd.
Lemma YiEb base off(start e y o:state 64 HostMemory.HostMemory)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YcR(YeI op)e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(YeI op,e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yjp Yni(effect_function(YiEa op)5)(YeI op)=true)by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(YiCy base off start e y o _ ev rec r Yb5 _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YFj f=true)in B||change(cc_bnd f=true)in B;unfold YFj,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
- assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
- intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(YfxT _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHG(set_locals ls(dec_clock x))z ev _ YbOU r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(YiD9 ev base off i Fe Loc);cbn in I;intuition lia.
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
Import QuQ QdA QKN QyV Qb0 QZ QT QbW QaF Qao Qb9 QaG Qfo QbE Qbn Qpx QKH Qqh QQ Qjy QUF QcNv QcM8 QcMA QY5 QcNw QTM Qai Qaq QJ QbD Qab Qaj QcNt QcOs QY QaK QN QG QdS Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcOD QP4 QaU.
Definition YiEc {F}(e:state 64 F)op ev rec base off site f args:=forall x p ls rt r z,reached(YeI op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z base off=Yl x base off.
Lemma YiEd(e o:S)op ev rec base off site f args:YH ev -> ((base=ev/\off=112) \/(o=e/\YiEc e op ev rec base off site f args)) ->YiCC(YeI op)e o ev rec site f args ->YcR(YeI op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr[(-> & ->)|(-> &WordKeep)]W.
- exact(YiCE _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At(Ix&Slot)Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl)) (eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.
Lemma YiEe(o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev -> (YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> ((base=ev/\off=112) \/(o=e/\YiEc e op ev rec base off site f args)) ->YcR(YeI op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YTc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiEd;[exact Fr|exact Mode|]. exact(YiCL input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi78 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiEd;[exact Fr|exact Mode|]. exact(YiCN input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8J input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YMa op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5s _(Yi7M input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(YiCK o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Yi6x input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl) (eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiEd;[exact Fr|exact Mode|].
exact(YiCH o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma YiEf base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->evaluate(YeI op,e)=(r,pre) ->YaZ r ->YSY ev base off -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> (base=ev/\off=112) \/YiEc e op ev rec base off site f args) ->rjbL e ev rec pre/\Yl pre base off=Yl a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(YeA a e ev rec Data Ex)as Se.
pose proof(Yee a e ev Data Pb)as Be.
assert(Ae:YZ e)by(unfold YZ,YaI in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yl e base off=Yl a base off)by(unfold Yl;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiEb base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YiEe e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma YiEg input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->evaluate(YeI op,e)=(r,pre) ->YaZ r ->rjbL e ev rec pre/\Yl pre ev 112=Yl a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YiEf ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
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
Import QuQ QdA QyV Qb0 QT Qaw QbW QaF Qao QaG Qfo QbE Qah Qgo Qsr Qpx QsF QQ Qac QUF QcMI QcOp QY5 QcMJ QTM QcOq QcOr Qai QJ Qab QcOt QY QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEh input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->evaluate(YeI op,e)=(None,pre) ->Y0G a pre ev bs tx msg fence first/\ Yd7 pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiEY op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(YTc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8J input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ys8 a u e x z Yb5 _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5t op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt Op Me Fr Ev At Yes Here En Ix(YMa op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a x addr Reg Key)))as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiEU start c lower M(Yac _ _ _ D)U P Hit(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(YiEg input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiEW c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ymo bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiEZ input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YIH a x pre ev bs tx msg fence first(conj Keep Reg) (YIH x c pre ev bs tx msg fence first Enter(YIH c z pre ev bs tx msg fence first Pass(Yi7k z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(Yi1 z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiEV op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QcOu.
Module QFy.
Import Qdf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuQ QdA Qb0 QT QbW QaF Qao Qfo QbE Qah Qpx QQ Qac QTM QcOu Qai QJ Qab Qbfw QY QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEi input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre,evaluate(YeI op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre,evaluate(YeI op,h)=(None,pre) ->lower<=clock pre ->Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\Yghl h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YiEh input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(YMa 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QFy.
Module QcOv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites Qa6 RunInvCont Qi7.
Import QpC SiteEm.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition YiEj:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f YiEj.
End QcOv.
Module QcOw.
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
Import QJ QN QT Qao Qaa ProtectedGlobal QcF Qko SiteTracker Qcs QZ.
Import panSem.
Import Qko Qdu QG QpM.
Import QRU QQ2 Qzt QN QT Qac QZ ProtectedGlobal Qas Qae Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM Qav Qcf QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT QN Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qaa Qac Qej.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QbA Qcs.
Import alignment.
Import alist.
Import QG QT QN QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 Qcs QcF Qac.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QzF QZ Qta Qao Qej Qae QN QT QJ Qac Qab.
Import QtH Qko QkC Qav Qcs.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QbA QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qac.
Import Qej Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg Qav QbA.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import Qh4 QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QbRG QEw.
Import QPP Qyh Qta SiteTracker QbQz QzF ProtectedGlobal.
Import QaP QbRK QbRL QtH QRn Qh8 Qav.
Import Qeg.
Import Q7S Qae QbRZ Qac Qaa Qbq QaR QaH Qbz Qa3 QPa QPO Qoz Qtb QbL Qao QBF.
Import QsL QbA Qcs Qkt QU5 QjD QE6 QadW.
Import FrameIterationWork Qa4 QZ Qab Qcu Qex QJ QN QG QT.
Import QaZ QaX.
Import ffi.
Import Qo3 QaMd QjD QCF Qcu QAx.
Import ProtectedGlobal.
Import Qj4 QbL QZ QsC Qa6.
Import MessageFields Qaa.
Import Qa2j QaA7 QaA6 QwZ QaZ Qtp.
Import QpC SiteEm Qav.
Import Qa4.
Import Qcs Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qta Qao Qrl Qbb Qyh Qmk Qab.
Import QeL SiteTracker.
Import QzF QaM QJ QN QT Qa3D.
Import Qcf QbfU EndsPush QcOv QPP QbRL QbRK QbRG QbA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition fd_if:=match Yeo with Seq a _=>a|_=>panLang.Skip end.
Definition YiEk:=match Yeo with Seq _ b=>b|_=>panLang.Skip end.
Definition YiEl:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YiEm:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition YiEn:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:Yeo=Seq fd_if YiEk/\fd_if=If YiEl YiEm fd_msg/\fd_msg=Seq YiEn Yti.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push YiEm=true/\ends_push YiEn=true.
Proof. vm_compute;split;reflexivity. Qed.
  Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(YaF stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiEo {F}(x z:state 64 F)args p ls rt r a:code x=Yi ->QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(YeP _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
assert(Sep:Yft(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(YaU stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(YaU stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(YhE _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.
  Lemma YiEp(fin m w:state 64 HostMemory.HostMemory)child rec parent prev:YFo fin child rec parent prev ->lreach(Yh guestFn_finish_child)fin Yti m ->evaluate(Yti,m)=(None,w) ->memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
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
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");YlC 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(YiEo m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite<-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(Yggt c last _ _ Body)as(vs2&b2&ls2&rt2&v2&u2&A2&L2&Ck2&Run2& ->).
assert(Cc:code c=Yi)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(Yg7I c _ b2 ls2 rt2 Cc En2)as(d&src&n&Av).
destruct(Yg7K fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd&Nb&Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(Yg78 c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;reflexivity.
Qed.
  Theorem YiEq(fin ds w:state 64 HostMemory.HostMemory)child rec parent prev:YFo fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8) ->lreach(Yh guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->exists sp cap,Yl fin parent 16=panSem.Word sp/\Yl fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ Yl w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(Yggu fin child rec parent prev EF Cr)as(sp&cap&S&C&Room&Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_&Fi&Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds YiEl)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(Yggq _ fin parent sp Site(YiEm,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(Ya2 _ _ _ _ E)as(m1&Ea&Ec).
pose proof(Yggq _ fin parent sp Site(YiEn,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold Yl in*;rewrite(YiEp fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QcOw.
Module QcOx.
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
Import QG5.
Import Parameters.
Import QAr QPO Qyh.
Definition YiEr:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition YiEs:=Y4A(strlit "scratch_release")(Yb5q(local_mark(strlit "child_mark"))).
Definition YiEt:=Y4A(strlit "frame_mem_release")(Yb5q(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:YjE=Seq YiEs(Seq YiEt YiEr).
Proof. reflexivity. Qed.
End QcOx.
Module QcOy.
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
Import QJ QN QT Qao ProtectedGlobal Qag QcF Qko Qck SiteTracker QZ QAr.
Import panSem.
Import Qko QcV Qdu QpM.
Import QRU QQ2 QU QN QT QZ ProtectedGlobal Qas Qae Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM Qag QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT QN QU Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qej.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qag CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QN QZ QfG QaH QJ Qa4 QaR Qab QaA QU.
Import Qao FrameIterationWork.
Import Qex Qag Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF.
Import extra.
Import Qub.
Import QQ2 QAr.
Import QPP QTK SiteTracker QFg QeL QsL QjD QzF QZ Qao Qej Qae QN QT QJ Qsy QU Qab Qag QaA.
Import QSi QtH Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal Qae.
Import Qej Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QaA QKL QbL QdF QsC Qck QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko QcV SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 QcV Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP Qyh SiteTracker QbQz QzF ProtectedGlobal.
Import QaP QtH QRn Qh8.
Import Qeg.
Import Q7S Qae QbRZ Qbq QaR Qag Qck QaH Qbz Qa3 QU Qsy QPa QAr QPO Qoz Qtb QbL Qao QBF.
Import QsL Qkt QU5 QjD QE6 QadW.
Import FrameIterationWork Qa4 QaA QZ Qab Qcu Qex QJ QN QT.
Import QaX.
Import ffi.
Import Qo3 QaMd QCF QAx.
Import QbL QsC.
Import MessageFields.
Import Qa2j QaA7 QaA6 QBB QwZ Qtp.
Import QpC SiteEm.
Import Qa4.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qrl Qbb Qab QeL QzF QaM Qa3D.
Import EndsPush QPP.
Import Qag QDT.
Import Qw4 Qow Qr0 QDy QHa QdF QcV ProtectedGlobal.
Import QT QN QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR Qao Qck QE6 Qsy Qtb QJ QaA Qcu.
Import QCC QjD QbRY Qh8 SiteTracker.
Import QbRZ QU5 QsL QG5.
Import QAr QPO Qyh QU.
Import QN QT Qe9 QdL Q9h Qa6 Qa0e QfR QsC.
Import GasLimit.
Import Qag QsL QCC QcOw QBP QcOx QBB Qck QSi QAr Qyh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition cr_ev:=match YNx with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match YNx with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:YNx=Seq cr_ev(Seq cr_cur Yeo) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\ exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true/\no_return cr_cur=true/\no_return fd_if=true/\keeps_key(strlit "ev")Ynj fd_if=true/\YiEk=YjE.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YiEu {F}(w t:state 64 F)rv parent:code w=Yi ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->evaluate(YiEk,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_&_&_&_&Tl);rewrite Tl,finish_arena_code in E.
destruct(YdA _ _ _ _ _(Ynh YiEs eq_refl)E)as(u&S&Next).
destruct(YdA _ _ _ _ _(Ynh YiEt eq_refl)Next)as(v&Fc&Tail).
destruct(Yb5o(strlit "scratch_release")(strlit "scratch_ptr")(Yb5q(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1&_&G1&M1&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(Yb5o(strlit "frame_mem_release")(strlit "frame_mem_ptr")(Yb5q(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2&_&G2&M2&_).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold YiEr in Tail.
destruct(Yrk _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&value&z&Ar&Lr&Cr&Er).
assert(Lp:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_&&_)%bool in Lr;[injection Lr as<- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(YaT0 _ z parent value 16 ltac:(vm_compute;reflexivity)ltac:(discriminate)Evv Cr)as(Mz&_).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _<-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.
  Theorem YiEv(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:YFo fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sp cap,Yl fin parent 16=panSem.Word sp/\Yl fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ Yl t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' &cp' &hp' &ew' &b' &sp' &cap' &fp' &_&M&_&Cur&_&G0&_).
destruct(Yg8C fin t rv rec parent Cur G0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymy(strlit "parent")YcE eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh&Sev& (e8&Scur)).
destruct fh_checks as(Nev&Ncur&Nif&Kif&_).
rewrite Sh in Rest,Pmid.
destruct(YdA cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1&A1&R1).
destruct(YdA cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds&A2&R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(Yfs3 _ _ _ _ A1)as((v1&V1&G1) &_).
cbn[eval]in V1;unfold Ya in Pm;rewrite Pm in V1;injection V1 as<-.
rewrite Scur in A2;destruct(Yfs3 _ _ _ _ A2)as(_&K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(YdA fd_if YiEk ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w&Ei&Et).
destruct(YiEq fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp&cap&S&C&Room&Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite(Yap _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold Yl in*;rewrite Mt,(YiEu w u rv parent Cw Evw Et);exact Hw.
Qed.
End QcOy.
Module QuR.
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
Import Qrc QlX QfW Qcu QdE Qk3 QG.
Import QaX QJ Qac QQ QN QT FrameIterationWork.
Import QZ Qad Qab Qbx Qbq QaR Qa4 QaG QbJ Qah QnW Qag Qck QjM.
Import QY QaH Qao SiteTracker Qae QsL QjD.
Import Qej QcQ QlE QaZ Qnp QjJ Qwe QtH Qmo QJ3 QbE Qh8 QbRS QB6 QRn Qzg Qtp Qrs QxK QbS0 Qad6 Qji Qld Qtl.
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
Lemma YiEw input ctxt s0 k lower head pre site fin a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->lower+1<=clock pre ->reached QG.entry_call start driver head ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->reached QG.entry_call start YR(dec_clock pre) ->follows_route Yw7 YR(dec_clock pre)YmZ site ->child_run YmZ site Qcu.finish_body fin ->w2n Yy<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start(Live&Restore&_)Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:Yj fin=Yj site)by(inversion Edge;reflexivity).
destruct(classic(Y0V(dec_clock pre)))as[Same|Dirty].
- pose proof(YdDL _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(Yj fin)a=memory(Yj(dec_clock pre))a);rewrite E;reflexivity.
- destruct(YdDK _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Mid;exact Mi).
change(memory(Yj fin)a=memory(Yj(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+pose proof(YdxB mid ep(proj1 Mm)Zero Run)as Eq.
change(memory(Yj ep)a=memory(Yj mid)a);now rewrite Eq.
+destruct(YeV input ctxt s0 k QG.entry_call YR(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(YdxC _ _ _ Route Step)as AtMid.
assert(F:YF fin child).
{ unfold YF;change(FLOOKUP(globals(Yj fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yap _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yj mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YD6 mid child)by exact(YVM(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
exact(proj1(proj2(YgN5 mid ep child Mm S(Yf2K _ _ child Mid(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem Y0P input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory)ep en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->reached QG.entry_call start YR(dec_clock x) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en -> (forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a) /\ (forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(YdH _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(YiEw input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+exact(YdyJ _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(YdyJ _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(YdyJ _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ydy4 _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem YiEx input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->reached QG.entry_call start YR(dec_clock x) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd -> (((forall a,parent_watch parent prev a ->Yeq(w2n a)(globals(dec_clock x))))) -> ((FLOOKUP(globals(dec_clock x))(strlit "ev")=Some(ValWord child))) -> ((FLOOKUP(globals(dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) -> ((memory(dec_clock x)rec=Word parent)) -> ((Yl(dec_clock x)rec 0=panSem.Word parent)) -> ((YH child)) -> ((YH parent)) -> ((w2n child+280<=w2n prev)) -> ((w2n prev+104<=w2n parent)) -> ((scratchStart<=w2n prev)) -> ((Yg8(dec_clock x)parent)) -> ((Yl(dec_clock x)parent 144=panSem.Word rd)) -> ((Yl(dec_clock x)parent 216=panSem.Word cp)) -> (((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) -> ((Yl(dec_clock x)parent 8=panSem.Word base)) -> ((Yl(dec_clock x)parent 16=panSem.Word sp)) -> ((Yl(dec_clock x)parent 232=panSem.Word cap)) -> ((w2n sp<w2n cap)) -> ((w2n cap<=1024)) -> ((w2n base+32*w2n cap<=w2n parent)) -> (((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) -> ((holds(suspended_output parent rec)(memory(dec_clock x)))) -> ((Yae(dec_clock x)parent)) -> ((FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) -> ((w2n fp<=w2n prev)) -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yeo ds ->memory ds=memory en ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) -> (((forall sn mid,lreach(Yh guestFn_finish_child)en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16))) -> (((forall ds v a,lreach(Yh guestFn_finish_child)en Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) -> ((YqK en child)) -> (((forall sn mid,lreach(Yh guestFn_finish_child)en YcE sn ->Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->YqK mid child))) -> (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAi parent prev) /\YvC x(YAi parent prev)))) ->YFo en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(Y0P input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(Yg8F(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(Yg8G(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->Yeq(w2n a)(globals en))))by(intros a A;eapply Yg8K;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(Yl en rec 0=panSem.Word parent))by(unfold Yl in*;rewrite R0;exact X5).
assert(E12:(Yl en parent 144=panSem.Word rd))by(unfold Yl in*;rewrite Pk by lia;exact X12).
assert(E13:(Yl en parent 216=panSem.Word cp))by(unfold Yl in*;rewrite Pk by lia;exact X13).
assert(E18:(Yl en parent 8=panSem.Word base))by(unfold Yl in*;rewrite Pk by lia;exact X18).
assert(E19:(Yl en parent 16=panSem.Word sp))by(unfold Yl in*;rewrite Pk by lia;exact X19).
assert(E20:(Yl en parent 232=panSem.Word cap))by(unfold Yl in*;rewrite Pk by lia;exact X20).
assert(E11:(Yg8 en parent))by exact(Yg8H(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(Yg8J(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(Yae en parent))by exact(Yg8I(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(Yg9b input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem YiEy input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->lower<=clock fin ->reached QG.entry_call start Qcu.finish_body fin ->YF fin child ->YH child ->YqK fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(YgN6 input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdBN _ _ _ AR)(conj(YdBN _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L&_);lia.
Qed.
End QuR.
Module Qmd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qa6 RunInvCont.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT Qj4 QbL QsC Qmk Qao Qa6.
Import MessageFields.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpM.
Import QRU Qzt ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QTK Qab.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP QsL Qao SiteTracker QbQz QJ QT QzF ProtectedGlobal.
Import QaP QRn Qh8 Qbq QaX Qeg.
Import Q7S QbRZ Qcu.
Import ffi.
Import QT QJ Qo3 QaMd QzF Qao Qa3 QCF Qcu QAx.
Import SiteTracker.
Open Scope N_scope.
Lemma YiEz(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.
  Lemma YiF0 {F} p(s:state 64 F)q u:lchild p s q u ->forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(YiEz _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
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
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(YiEz _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(YiEz _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(YiEz _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(YiEz _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
Qed.
  Theorem YiF1 {F} root(s:state 64 F)q u:lreach root s q u ->forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _<-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(YiF0 _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End Qmd.
Module Qri.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg QjD.
Import SourceSemantics.
Import lemmas.
Import asm.
Import QPP SiteTracker QFg QeL QEN QsL QjD QzF QJ.
Import QTK Qau Qh5 QT Qa6 Qao Qbb Qgn Qab Qa8.
Import alignment.
Import Qau QXJ Qg7 Qh8.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qa6 RunInvCont.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ ProtectedGlobal.
Import QT Qj4 QbL QsC Qmk Qao Qa6.
Import MessageFields.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel QHc LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDM.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpM.
Import QRU Qzt ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QjD QCJ.
Import QT Qao QaH FrameIterationWork QJ Qab.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QTK QEN QjD Qab.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel QHc.
Import QEw.
Import QPP QsL Qao SiteTracker QbQz QJ QT QzF ProtectedGlobal.
Import QaP QRn Qh8.
Import Q7S QbRZ Qcu.
Import ffi.
Import QT QJ Qo3 QaMd QzF Qao Qa3 QjD QCF Qcu QAx.
Import SiteTracker.
Import Qh8.
Open Scope N_scope.
  Lemma prefix_child {F}(e sn:state 64 F):lreach(Yh guestFn_finish_child)e YcE sn ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcE<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(YfsP _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(YfsN _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  End Qri.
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
Import QbK QU Qae Qad Qbu QsL.
Import QjD QaH FrameIterationWork Qej QcQ Qa4 Qb6.
Import QaR QdE QlE Qnp Qcu QjJ Qwe QtH QuO QzF Qmo Qta Qsy Q4t Qah Qai QaX Qw2 Qyh QJ3 QbE Qh8 QbRS QB6 QRn Qbq QfW QcR QjM QbRX QbRZ QdL Qcp Qih QAx QBP Qrs QBK Qg3 Qcm Qtp Qji Qld.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import QuR QBP Qtp QaP Qaa Qa4 QaR Qcu QY QtH.
Theorem YiF2 input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev rd cp hp ew base sp cap fp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcu.finish_body fin -> (forall a,parent_watch parent prev a ->Yeq(w2n a)(globals fin)) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg8 fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yae fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Yki \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Yti s ->eval s(YlC 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqK fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAi parent prev) /\YvC x(YAi parent prev)) ->YNg fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(Yg7w fin t rv Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:YNg fin mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Fsn;exact(proj1 M)).
split.
+intros a A;pose proof(proj1(Yg7A parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite<-Gsn in Oa.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Ev).
destruct(YgNA input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC(Yaa _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_&KeepMid&_).
rewrite(KeepMid a ltac:(lia)ltac:(right;lia)),Msn;reflexivity.
+exists ew;rewrite(Yg6G sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(YdDM sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(Yg7s fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu& (ew' &Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma YiF3 input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcu.finish_body fin ->YFo fin child rec parent prev ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->YNg fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Run.
exact(YiF2 input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem YiF4 input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcu.finish_body fin ->mapped fin ->YF fin child ->YH child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->Yl fin rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yeq(w2n(rec+n2w 8)%w)(globals fin) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(Yg8C fin t rv rec parent Cur P0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymy(strlit "rec")YcE eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymy(strlit "parent")YcE eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL&FcH&FcA).
assert(Mid:Yl mid rec 8=panSem.Word prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':Yeq(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Act).
destruct(YgNA input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo(conj FcL(conj FcH FcA))(Yaa _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_&KeepMid&_).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply Yo;lia).
unfold Yl;rewrite(KeepMid(rec+n2w 8)%w ltac:(lia)ltac:(left;lia)),Msn;exact P8.
- pose proof(YdDM sn mid NK Pre)as ->.
unfold Yl;rewrite Msn;exact P8. }
destruct(Yg8D mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev&Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem YiF5 input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j ->lower<=clock y ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->Yl(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->Yeq(w2n(rec+n2w 8)%w)(globals(dec_clock x)) -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(YeC,YaX(dec_clock x))=(None,mid) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->YFo en child rec parent prev/\Yg84 en/\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8)) -> (forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)) /\ exists en z rv,evaluate(Yh guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\Yj y=Yj z/\ YFo en child rec parent prev/\(forall sn mid,lreach(Yh guestFn_finish_child)en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb8 x)by exact(reached_trans _ _ _ _ _ _ H(Ycl head x Pre)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YmC y)by(destruct(Yfe y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg88(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcu.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)]; [|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_&Room&_);exact(Yg85 en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF&_&Cr8).
destruct(YiF3 input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz& (ew&Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(destruct EF as(_&_&_&_&_&_&_&_&_&_&_&Cu&_);exact Cu).
destruct(Yg8E en z rec rv(proj1 Men)CurEn FRun)as(Fz3&Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(YiEw input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(YiEw input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48))).
{ change(FLOOKUP(globals(Yj y))(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)));rewrite Fz4;unfold Y8;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56))).
{ change(FLOOKUP(globals(Yj y))(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)));rewrite Fz3;unfold Y8;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a)by(intros a Ha;exact(YiEw input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:Yl en rec 8=panSem.Word prev).
{ assert(H8:w2n Yy<=w2n(rec+n2w 8)%w)by(rewrite Yo by lia;change(w2n Yy)with scratchStart;lia).
unfold Yl;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:Yeq(w2n(rec+n2w 8)%w)(globals en)).
{ unfold Yeq;rewrite(YdyJ _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(YdyJ _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_&_&_&_&_&_&_&_&_&_&EvEn&_&_&G0en&FcEn&_).
destruct(YiF4 input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz&Cuz).
assert(R5:YF y parent)by(unfold YF;change(FLOOKUP(globals(Yj y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(Yj y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(Yg7A parent prev a FrP Gp A))as Up.
change(memory(Yj y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(YiEw input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n Yy)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(Yj y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End QcOz.
Module QcP0.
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
Import QG QT QN QQ Qao QZ QaG QJ Qaf Qa4 QaR Qab QU Qcu QjM QjD Qah Qai QtH.
Import SiteTracker Qej Qae Qad Qad6 Qh8 Qb9.
Import QcQ QjJ Qmd QbxJ Qri Qji Qld.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import Qri QjM Qao.
Theorem YiF6 input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall rec,YgY start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Qcu.finish_body fin ->evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YF fin child ->YH child ->forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(YiF1 _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(YgN6 input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(YVM fin sn child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
assert(NR:YD6 mid child).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdDM sn mid Other Run)].
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(YgNA input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc(Yaa _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdBN _ _ _ AR)(conj(YdBN _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L&_);lia.
Qed.
Theorem YiF7 input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r(child parent prev:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall rec,YgY start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Qcu.finish_body fin ->evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YF fin child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Yg8 fin parent ->YrV fin parent prev ->forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\ Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
pose proof(Yaa _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(YiF1 _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite Frame;exact(YJ _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base&sp&cap&fp&top&C8&C16&C232&Le&Cap&Lb&Fit&Tp&Fpt&Lfp&Ord&Top).
pose proof Fp as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(YfRj i I)as Small.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdDM sn mid Other Run);unfold Yl;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(QtH.frame_offset parent i Fp Small).
assert(O:Yeq(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n Yy<=w2n(parent+n2w i)%w)by(change(w2n Yy)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Ch;exact Ev).
destruct(YgNA input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc Visit Frame Child Kind Run Lmid)as(_&Keep&_).
unfold Yl;rewrite(Keep(parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(YhGk sn mid(w2n parent)Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]])Run)as(fp' &sp' &Fp' &Sp' &Ord').
pose proof Fp' as Fm;rewrite(YhGj sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as<-.
destruct Ord' as(O1&O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(YfRt fin mid parent prev Fields Room)|].
split;[exact(YhGm input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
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
Import QY QaU QZ Qac Qab QG QbK Qae Qad Qbu QsL QjD QaH.
Import FrameIterationWork Qej QcQ Qa4 Qb6 QaR QdE.
Import QlE Qnp Qcu QjJ Qwe QtH Qmo Qah Qai Qcl QaX Qkt Qa3 QJ3 QbE Qh8 QbRS QB6 QRn Qbq QfW QcR Qbz QgG Qcp Qih Qg3 Qcm QxK QaK8 QbW Qvi QDb QAc QtN QdL QcI QcOy QBQ Qjp Qji.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcOz QuR QcP0 QaP Qaa Qa4 QaR Qcu QY QtH.
Theorem YiF8 input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start lower ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j ->lower<=clock y ->YbZ start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) -> (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) -> (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yl x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(YeC,YaX(dec_clock x))=(None,mid) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yeo ds ->memory ds=memory en ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAi parent prev) /\YvC x(YAi parent prev)))))) ->exists child rec parent prev rest root stack fp,YaB x child rec/\nested_frames root stack((child,rec)::(parent,prev)::rest) /\ spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack/\parked_banks(memory x)((parent,prev)::rest)=true/\ Yae x child/\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true/\ (forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\Yvi y parent prev/\Yg8 y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb8 x)by exact(reached_trans _ _ _ _ _ _ H(Ycl head x Pre)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YmC y)by(destruct(Yfe y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg88(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcu.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y0P input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(Y0g start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yl x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yo by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yl in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yl in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg7D x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(r,z) ->lower<=clock z ->YqK en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0P input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiEy input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yh guestFn_finish_child)en YcE sn ->Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->YqK mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0P input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiF6 input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:Yeq(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yo by lia;lia]]. }
assert(R216:Yl x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(r,z) ->lower<=clock z -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0P input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiF7 input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(Yg8H(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yl;rewrite(Yg8F(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybt x parent 144)as R144.
destruct(YiF5 input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with conj Mg(conj CMg IC)=>let RC:=RcMake ep en r z Route Edge Ven FRun Lz in let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in let RF:=RfMake ep en r z Route Edge Ven FRun Lz in let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in let EF:=YiEx input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(Yggm en child rec parent prev EF Cr2)Cr8)end))as(W&E&R3&R5&R6&Rsp& (en' &z' &rv' &FRun' &Fz' &EF' &Cr8' &Hi')).
destruct(YiEv en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0&cap0&S0&C0&Room0&Hz).
pose proof EF' as(_&_&_&_&_&sp1&cap1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&S1&C1&_&Lim1&_).
rewrite C0 in C1;injection C1 as<-.
assert(HBy:exists sp',Yl y parent 16=panSem.Word sp' /\w2n sp'<=w2n(Y8(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold Yl;change(memory(Yj y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n Yy<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia. }
assert(Cx:Y8(memory x)parent 232=cap0).
{ unfold Y8;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite<-(Hi' _ H232);unfold Yl in C0;rewrite C0;reflexivity. }
rewrite Cx,Yo by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:Yvi y parent prev).
{ exists base,cap,(Y8(memory x)rec 48).
split;[unfold Yl;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold Yl;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:Yg8 y parent).
{ destruct HBy as(sp' &S' &Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold Y0C,YcDC in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_&_) & ((Lo56&Le56) &_)).
pose proof PlP as(b1&s1&c1&f1&t1&B1&_&_&_&_&Lb1&_).
rewrite B in B1;injection B1 as<-.
assert(Cx:Y8(memory x)parent 232=cap)by(unfold Y8;unfold Yl in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(Y8(memory x)rec 56),(Y8(memory x)rec 48).
split;[unfold Yl;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold Yl;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QcP1.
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
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QJ QT Qao QQ SiteTracker QaU.
Import QZ Qab QG Qae Qbu QsL.
Import QaH FrameIterationWork Qa4 QaR QdE QlE.
Import Qnp Qcu QjJ QtH Qmo Qah Qai Qaw QaX QJ3 QbRS QB6 QRn Qbq QfW QcR Qcp QAc Qgz QdL QcI QBn Qox Qji.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcP1 QaP Qa4 QaR Qcu QtH.
Theorem YiF9 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(lower+1) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j ->lower+1<=clock y ->YbZ start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\ (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) /\ (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yl x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(YeC,YaX(dec_clock x))=(None,mid) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yeo ds ->memory ds=memory en ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAi parent prev) /\YvC x(YAi parent prev))))))) ->Yg5Q start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiF8 input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:Yei x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(Yg9c start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QcP2.
Module QQp.
Import Qji QcP1 QcP2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei Qvy Qlz Qgx QeO QcI QZ Qgz Qhw QaF Qcp FrameIterationWork Qa4 QbT Qam QbN Qbq QaR QaH Qkr Qai Qaz Qb5 QJ Qjw QcKG Qpr QN QG Qap Qio.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Definition YiFA {F}(x:state 64 F):=exists child top tail p r,YaH x child top tail/\List.In(p,r)tail/\Yl x r 16=panSem.Word(n2w 2).
Lemma YiFB input ctxt s0 k cut head x y j bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->YbH(dec_clock x)y j -> (YiFA x ->Yfm x y bs tx msg fence first) ->YbZ start y/\YoA bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(YiF9 input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiF8 input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yei x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaH x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(YiFA x))as[Yes|No].
- exact(Yi0t bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs(Pass Yes)Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:YaH y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T);injection T as<- <- <-.
exact(Yqs x y parent prev _ _ More(proj1(YqG _ _ _ _ _ Sub))Obs). }
apply(Yi0j bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite<-Tag;symmetry;apply Obs;exact(proj1(YqG _ _ _ _ _ Sub) (p,r)I 16 ltac:(cbn;tauto)).
Qed.
Definition YiFC {F}(start head:state 64 F)cut bs tx msg fence first:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x ->YbH(dec_clock x)y j -> (YiFA x ->Yfm x y bs tx msg fence first) ->YbZ start y/\YoA bs tx msg fence first y.
Definition YiFD {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j ->YiFA x ->Yfm x y bs tx msg fence first) /\ (~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybj(YaX(dec_clock x))pc in ~Yfd a b ->List.In(w2n b)YfS ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->YbZ start y/\YoA bs tx msg fence first y).
Lemma YiFE {F}(start head:state 64 F)cut bs tx msg fence first Live:YiFC start head cut bs tx msg fence first ->YiFD start head cut bs tx msg fence first Live ->Yi1E start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop&Dispatch).
destruct(classic(YbH(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QQp.
Module QoZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qd0 BBCall QbS8 Qqa Qlz QgL QZ QbS2 Qhw Qc5 QbN Qkg QpO Qbz Qjw Qa3 Qio.
Import QcNQ QaG.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YiFF {F}(a u:state 64 F)bs tx msg fence first:=forall ev rec tail child fresh m,YaH a ev rec tail ->YaH u child fresh((ev,rec)::tail) ->Yjk u fresh ev rec(n2w 2)m ->exists key,Yl u m 32=panSem.Word key/\ w2n child+280<=w2n(m+n2w 32)%w/\Ycj u bs tx msg fence first key.
  Definition YiFG {F}(a u:state 64 F)bs tx msg fence first:=forall key,YiB1 a u key ->Ycj u bs tx msg fence first key.
Lemma YiFH {F}(a u:state 64 F)bs tx msg fence first:YiB2 a u ->YiFG a u bs tx msg fence first ->YiFF a u bs tx msg fence first.
Proof.
intros(c&r&cm&key&Act&Cur&_&_&Slot&Addr&Above&Trace)Hold ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E&R&_);unfold YF in Act.
rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as<-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.
Lemma YiFI(start a u:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec tail root stack:YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YWP start a a u ev rec tail lower/\YiFF a u bs tx msg fence first ->Yfm a u bs tx msg fence first ->YoA bs tx msg fence first a ->YoA bs tx msg fence first u.
Proof.
intros C Nest[((Out&Obs) &_)|((Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_) &New)]Pass Keys.
- pose proof(proj1 Out)as(E&R&_).
exact(Yi0l bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(YqG _ _ _ _ _ Nest))as Links.
pose proof(Yqs a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaH u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(Yi0n bs tx msg fence first a u ev rec tail root stack child fresh C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_&_&T&Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as<-.
exact(New ev rec tail child fresh m C Next Link).
Qed.
Definition YiFJ {F}(a u:state 64 F)(v:N):=List.In v Yo9/\ ((v=244 \/v=250) ->exists z,Yg9i a z v/\u=set_locals(locals a)z) /\ (v=242 ->exists z,YgA0 a z/\u=set_locals(locals a)z) /\ (v=241 ->exists z,YgA4 a z/\u=set_locals(locals a)z) /\ ((v=240 \/v=245) ->exists z,Y8c a z v/\u=set_locals(locals a)z).
End QoZ.
Module QdX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd0 BBCopy QLW Qlz Qgx QeO QcI Qq2 QsT Ql9 QaF Qcp FrameIterationWork Qa4 QbT Qam QgZ Qbq QaR QaH Qkr Qaz Qb5 QCR QJ Qjw QQp QN QCW Qap Qpy Qso QfE QgA.
Import QoZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yyu v:List.In v YfS ->v<>86/\v<>87/\~List.In v YfSm/\v<>81/\v<>82/\v<>83/\ v<>243/\v<>253/\~List.In v[55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(YfSm++[86;87;81;82;83;243;253;55;57;62;94;32])))YfS=true)by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v(YfSm++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite<-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.
Lemma YCD {F}(x y:state 64 F)j pc(b:word 8):let a:=Ybj(YaX x)pc in eval x(Ybb(strlit "ev")0)=Some pc ->eval a Yaq=Some(ValWord(w2w b)) -> ~Yfd a b ->List.In(w2n b)YfS ->YrZ x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(Yyu _ Writer)as(J&Ji&Ar&LoadN&Wide&Narrow&_).
assert(Bad:Yq0(w2n b)=false).
{ destruct(Yq0 _)eqn:E;[exfalso;apply No;left;exact(YfKp b E)|reflexivity]. }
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
Definition YPR {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/ (v=49 \/v=63) \/v=59 \/ (v=60/\Yer a) \/ (List.In v Yn5/\Yer a).
Definition Yrp(start:state 64 HostMemory.HostMemory)lower:=dispatch_ready 71 YiBD start lower/\ (forall byte,List.In byte Yn5 ->dispatch_ready byte YiBz start lower) /\ dispatch_ready 255 YuX start lower/\ dispatch_ready 93 Yi2P start lower/\ dispatch_ready 84(Y3U start)start lower/\ dispatch_ready 85(YxY lower)start lower/\ YT5[60;59]start lower.
Definition YiFK {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j ->YiFA x ->Yfm x y bs tx msg fence first) /\ (~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybj(YaX(dec_clock x))pc in ~Yfd a b ->List.In(w2n b)YfS ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc -> ((YPR a(w2n b) \/List.In(w2n b)Yo9) ->Yfm a u bs tx msg fence first) /\ (~YPR a(w2n b) ->YbZ start y -> (YiFJ a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiFG a u bs tx msg fence first) /\ (~List.In(w2n b)Yo9 ->YoA bs tx msg fence first y))).
End QdX.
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
Import asm.
Import QbYg QZ Ql3 Ql9 QbW Qaa Qao Q61 QaU Qqh QQ QfO Qac QcOD QcOH QN Qk4 QbDx Qar Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YiFL {F} base0 off(s t:state 64 F)ev rec err:mapped s ->YH ev ->YSY ev base0 off ->w2n rec+104<=w2n ev ->YZ s ->child_arena s rec ->YaB s ev rec ->evaluate(Ybl,s)=(Some(Exception evm_tag err),t) ->Yl t base0 off=Yl s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfR3 s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdO s u ev rec).
{ apply(Yfx7 s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
assert(Il:Yl last base0 off=Yl u base0 off).
{ destruct Cases as[->| ->].
- exact(YiDB base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:YZ u)by(unfold YZ,YaI in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
apply(proj2(YgR0 u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yl in Il|-*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiD9 ev base0 off _ Fr Loc);lia.
Qed.
Lemma YiFM {F} base0 off(s t o:state 64 F)ev rec r:mapped s ->YH ev ->YSY ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->evaluate(Ybl,s)=(r,t) ->Yah r -> (r=Some(panSem.Return(ValWord(n2w 1))) ->Yl t base0 off=Yl s base0 off) ->Yl t base0 off=Yl s base0 off.
Proof.
intros M Fe Loc Gap((Sen&_) &_&Aen)Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(YiDC base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(YiFL base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End QcP3.
Module QcP4.
Import QaM QcOD.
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
Import QaD QuQ Q3q Qbg4 Qcx QyV QjP QZ QT Ql3 QU QbW Qao Qfo QFI QaU QCS QFE QDc QRN Qbn QbO1 Qkg Qqh QaM QQ QfO Qbd Qac QcNy QJ Qab Qaj Q9f QcP3 QN Qkj QSE QcG.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiFN base off(e t:S)ev rec op r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall pre rr,evaluate(YeI op,e)=(rr,pre) ->YaZ rr ->rjbL e ev rec pre/\Yl pre base off=Yl e base off) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YBk en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeI op,e)=(None,pre) ->caller_path Yb5 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFC v en ->Yl mid base off=Yl en base off) ->Yl t base off=Yl e base off/\ (forall err,r=Some(Exception evm_tag err) ->YaB t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=Yh(Yax op))in*.
assert(Cut:exists tgt reject pay,prefix_target Yb5 nil p=Some tgt/\ tgt=Seq(If YAI reject pay)QFI.after_started/\ QcG.falls_through(If YAI reject pay)=true/\ (reject=YAc \/reject=YCR) /\(pay=cc_pay \/pay=YvO)).
{ unfold p;destruct Op as[->| ->].
- exists YTQ,YCR,YvO;destruct call_cut as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YTR,YAc,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeI op,e)=(r,t) \/exists u last,caller_path Yb5 tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(Yhc _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YEL _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaZ r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:Yl u base off=Yl e base off)by(unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite<-K;unfold Yl;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If YAI reject pay,u)=(None,m) /\ evaluate(QFI.after_started,m)=(r,last)) \/exists err,evaluate(If YAI reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaE _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:YaB m ev rec ->Yl m base off=Yl u base off ->Yl last base off=Yl u base off/\ (forall err,r=Some(Exception evm_tag err) ->YaB t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(YeA last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
exact(proj1(YOA m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)). }
rewrite<-Same;destruct(YiCu m ev rec base off Fe Gap St Loc)as(Cls&_&Words&Apart&_).
exact(Yf8w _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(YiDF base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
*exact(proj1(proj1(YfxO u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(YfxZ u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(Yfyb pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:Yl mid base off=Yl en base off).
{ apply(YiFM base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(Y5E _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:Yl m base off=Yl u base off).
{ unfold Yl in Keep|-*;now rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y4N m last _ Hs TailRun)as(v& ->).
split;[rewrite(QFI.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
*refine(Tail _ Km);apply(YeA mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)).
exact(proj1(proj2(YfxC en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+split;[exact(YiDF base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(YeA last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(YfxP u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(Yfxa u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj last=Yj mid).
{ destruct Kp as[->| ->];[exact(YfXo _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfY1 _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(YiFM base off en mid e ev rec _(path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
*unfold Yl in Keep;now rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
*intros err0 _;apply(YeA mid t ev rec(f_equal(@Yx HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(YfxK en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)).
Qed.
Definition YiFO(e t:S)ev rec op r Op M Fe Gap:=YiFN ev 112 e t ev rec op r Op M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcP4.
Module QcP5.
Import QaM QyV Q3q QcOD QuQ Qbg4 Qbn Qqh.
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
Import QdA Qb0 QZ QT QU Qf6 QbW QaF Qao QcNK Qfo QbE Qah QaU QbF6 Qpx QQ QbM QfO Qbd Qac QcNy Qai Qaz QJ Qab Qaj QcP4 QcOt QgH QY QaK QN QG Qap QfN Qhv Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiFP base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->paid_ready h(Yax op)) ->YSY ev base off -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre rr,evaluate(YeI op,h)=(rr,pre) ->YaZ rr ->rjbL h ev rec pre/\Yl pre base off=Yl a base off) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall en mid,reached(Yh(Yax op))h(Yh guestFn_generic_call)en ->rjbL h ev rec en ->YBk en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeI op,h)=(None,pre) ->caller_path Yb5 tgt v(Yh(Yax op))h ->Yx pre=Yx v ->Yx en=Yx v ->YFC v en ->Yl mid base off=Yl en base off) ->Yl u base off=Yl a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->evaluate(Yh(Yax op),h)=(r,t') ->Yah r ->Yl t' base off=Yl a base off/\ (forall err,r=Some(Exception evm_tag err) ->YaB t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yl h base off=Yl a base off)by(unfold Yl;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
refine(YiFN base off h t' ev rec op r Test Mh Fe Gap Loc _(Ready h AtH En)Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(YiG Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(YiCu a ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfXu _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(Yl z base off=Yl a base off).
unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(YfXv _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep&St).
assert(Slot:Yl z base off=Yl a base off).
{ unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeA t' z ev rec MGz(St exn eq_refl))as Sz.
pose proof(YI _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
Lemma YiFQ input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->paid_ready h(Yax op)) ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(YiFP ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready(or_introl(conj eq_refl eq_refl))_ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(YiEg input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as At.
destruct(YiAf input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent.
Qed.
End QcP5.
Module QgU.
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
Import QgV QJ QN QG QmJ QcM5 QT Qab QaF QQ Qac QcNn QcNp QcNr.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpx QaK Qb0 QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr QbW Qao.
Import ListNotations.
Import Q2M QJo.
Import QcM6.
Import BBCall BBCopy QcI QgV QsT QaF Qcp FrameIterationWork Qa4 QbT Qam QcJk Qbq QaR QaH Qkr Qaz QCW QG Qap QmJ Qqi Qar.
Import Qac QQ QN QJ Qab QbW Qao QcK5 QbE QpO Qbz QcNL QbM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import BBCall Qbo QyV QUF QP4.
Import QcM8 QcMA QcMC QcMH QYf Qfo QaG QTM QbWk QdA QgT QY5 QcMI.
Import Qiv.
  Import Qqi QcNv QcNw QcNy QcNz Qbg4 QY QcO0 Qbfw Qdf QaM Qkp Qs6.
Definition YCe(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yam a bs pl rows n bo arr tx log builder msg fence first/\ Ybh a ev msg/\YcC bs tx msg fence first x ev/\ (Yae a ev ->YZ(dec_clock x) ->forall h pre,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(YaY a(n2w(w2n op))) ->evaluate(before_mark Yb5(Yh(Yax(w2n op))),h)=(None,pre) ->lower<=clock pre ->Y0G x pre ev bs tx msg fence first/\ Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).
Lemma YiFR start lower:YCe start lower ->Yi8N start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
Lemma YiFS start lower:mapped start ->YCe start lower ->YiCW start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(YAa _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
refine(Y0k h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YMa 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QgU.
Module QcP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgL QuQ QbON Q3q QED QdA Quz QyV QZ QT Qao QaG Qfo Qm2 QaM QQ Qbd QJ Qaj QcNJ Qnl QN Qdf Qk4 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiFT {F}(h pre:state 64 F)ev root:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybu pre bs pl rows n bo arr tx log builder root fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ exists pm addr,Yl h ev 112=panSem.Word pm/\YfyU ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\Yl pre pm 32=panSem.Word addr/\ (YcG bs addr \/Ycj pre bs tx root fence first addr).
Lemma YiFU(h pre u en:S)ev op root tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->evaluate(YeI op,h)=(None,pre) ->caller_path Yb5 tgt u(Yh(Yax op))h ->reached(Yh(Yax op))h Ybl en ->Yx pre=Yx u ->Yx en=Yx u ->YFC u en ->YiFT h pre ev root ->YiAd en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&Tables&Log&Key).
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(YUu h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,Yct bs tx root fence first pre addr ->Yct bs tx root fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx root fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbJ _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QcP6.
Module QcP7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR QbSC QgK BBCopy Qbfw QdA QcI Qkp QZ QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG QbE Qah QaJ QSx Qcm Qbq QaR QQ QbM QaH Qkr Qac QTM Qiv Qai Qaz QJ QgT QdX QcP5 Qs6 QY QN QgU QCW QG Qap Qm9 QfE Qla Qqi Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Import QT Qab QuQ Qbn Qfo QcNy QdA QcOt QRh QaF QgL Qb9 Qjy Qaq Qb0 Qhv QaK Qpx.
Definition YiFV {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YiEc h op ev rec root 32 site f args.
Definition YiFW {F}(a:state 64 F) (op:N)root:= (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre rr,evaluate(YeI op,h)=(rr,pre) ->YaZ rr ->Yl pre root 32=Yl a root 32).
Import QcNK QcP6.
Definition YiFX {F}(a:state 64 F) (op:N)ev lower root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre,evaluate(YeI op,h)=(None,pre) ->lower<=clock pre ->YiFT h pre ev root.
Definition YiFY {F}(a:state 64 F) (op:N)ev lower root:=YiFW a op root/\YiFX a op ev lower root.
Lemma YiFZ input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Yhyt a msg ->YiFV a op ev rec msg ->YiFW a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(YiEf msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow(or_intror(Yhyv a msg Root)) (fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.
Lemma YiFa input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->Yrp start lower ->YCe start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->forall base off,((base=ev/\off=112) \/ (off=32/\Yhyt a base/\YiFY a(w2n op)ev lower base)) ->Yl u base off=Yl a base off.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(YiBX _ _(YiBZ _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi8M a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypc bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(YgQ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycs a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMF(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcC bs tx msg fence first a ev)by exact(YfA bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(YaY a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAa _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(Y0k h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YMa 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> &Root&Pre&Success)].
- exact(YiFQ input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(YiFP base 32 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready(or_intror(Yhyv a base Root))_ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(YiEg input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow)) (Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAa _ _ _ _ _ CutPath)as(w&RunW&L).
unfold YeI in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia. }
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec D Visit(path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien))Fr Gap(proj1(proj1 Ien)) (or_intror Rows)U P(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Path Body Call))Call)base Rows(YiFU h pre v en ev(w2n op)base tgt Lop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))Fr Ev Prefix CutPath Inner Data MGen Args(Success h AtH En pre Prefix Time))).
Qed.
End QcP7.
Module QcP8.
Import QFy Qdf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuQ QdA Qb0 QT QbW Qan QaF Qao Qfo QbE Qpx QTM QcOu Qai QJ Qab QcP7 QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFb input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre,evaluate(YeI op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->YiFX a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(YiEi input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QcP8.
Module QcP9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuQ QKN QyV Qb0 QZ QT Qp6 QU QJo QbW QaF Qao QzK Qfo QaU Qpx QsF QQ Qac QcM9 QP4 Qai Qaq QJ Qab Qaj QcOa QY QN QG Qak QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFc input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeI op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->Yl fin msg 32=Yl v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ys8 a u e v fin Yb5 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi79 site=true).
{ unfold Yi79;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi7K _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YVq input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiE6 input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcP9.
Module QcPA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QuQ QdA QKN QyV Qb0 QZ QT Qp6 QkX Qod QJo QbW QaF Qaa Qao Qb9 QzK Qfo QbE QaU Qsr Qpx Qqh QsF QQ QbM Qjy Qac QcMN QY4 QUF Qai Qaf Qaq QJ Qab Qaj QcP9 QcOa QY QaK QN Qkl QG Qak QIU Qhv Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFd input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeI 241)e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Yl fin msg 32=Yl x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
destruct(Ys8 a u e x fin Yb5 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
destruct(Yfq x ev rec(proj1(proj1 Live)))as(sp&Spen&SpLo&SpRec).
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yi7z input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _ Order(proj1 Range)(proj2 Range)Arg Ien Spen(proj1 Fe)ltac:(lia))as(_& (Keep&_) &_).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiFe input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->forall x p ls rt r z,reached(YeI op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YTc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YJg f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiE8 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiFc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiFd input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcPA.
Module QcPB.
Import Qbn.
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
Import QZ QT QbW Qao Qb9 QbE QFI QaU QbDw QKH Qqh QaM QQ Qjy Qbd Qac Qqp Qaq QJ QbD Qaj QcOD Qly QN QG Qkj Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiFf base off(start e t:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall pre rr,evaluate(Ydw(Yh f0),e)=(rr,pre) ->YaZ rr ->launch_cell e ev rec base off pre) ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(Yh f0,e)=(r,t) ->Yah r -> (forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->Ymv en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yl mid base off=Yl en base off) ->Yl t base off=Yl e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f0))=fst(Ylp(Ypt op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgC[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f0)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(Ydw(Yh f0),e)=(None,pre) ->Yx pre=Yx en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre&Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(YfR1 op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+unfold Yl;now rewrite(f_equal(@memory 64 _) (One Success):memory t=memory mid).
+pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(YfxC en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_&Bm).
assert(Sp:YaB post ev rec)by exact(YeA mid post ev rec(f_equal(@Yx HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(YiCu post ev rec base off Fe Gap Sp Loc)as(Cls&_&Words&Apart&_).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Fp:memory post=memory mid).
exact(Yf8w _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfR2 op _ e t err Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&Inner&Qg&Throw&End)].
+exact(proj2(PrefixCells t _ Early eq_refl)).
+destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold Yl;now rewrite(f_equal(@memory 64 _)End:memory t=memory mid).
Qed.
Theorem YiFg base off(start e t:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(launch_cell e ev rec base off)site f args) ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(Yh f0,e)=(r,t) ->Yah r -> (forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->Ymv en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yl mid base off=Yl en base off) ->Yl t base off=Yl e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(YiFf base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(YiCz base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
Qed.
End QcPB.
Module QcPC.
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
Import QZ QT QU QbS2 Qf6 QbW QaF Qao Qb9 QbE QaU QKH Qqh QQ Qjy Qbd Qaz Qqp QbF3 Qaq QJ QbD Qab Qaj QcNI QcOD QcPB Qly QgH QY QN QG Qap QdS QfN Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiFh base off(start s t:S)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSY ev base off ->YaB s ev rec ->Yae s ev ->YZ s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY s(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args) -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY s(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(launch_cell e ev rec base off)site f args) ->evaluate(Yz,s)=(None,t) -> (forall h en mid flag,reached Yz s(Yh guestFn_generic_call)en ->quiet_path s en ->Yx h=Yx s ->rjbL h ev rec en ->Ymv en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yl mid base off=Yl en base off) ->Yl t base off=Yl s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(YiG Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg9h op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yj h=Yj(YaY s(n2w op)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeA s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(YiCu s ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YerF _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yl t' base off=Yl h base off).
{ refine(YiFg base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yl z base off=Yl s base off).
{ unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(YfXV _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yl t' base off=Yl h base off).
{ refine(YiFg base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yl z base off=Yl s base off).
{ unfold Yl;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(YfxL start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeA t' z ev rec MGz St)as Sz.
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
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
Import Qb0 QZ QT Qp6 Q2M QJo QbW QaF Qaa Qao Qb9 QRL Qpx QKH QsF QQ Qjy Qai Qaq QJ QbD Qab Qly QaK QN QG QCI QAR Qhv QcNs Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFi input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P) ->YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(Yi3i e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At(Ix&Ptr)Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(Yi6p a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(Ydw(Yh f0))e site x1 ->QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->Y60 rec(set_locals ls1(dec_clock x1)))by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+exact(Yg9n input ctxt s0 k lower a u e e ev rec YgC(Yh f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+rewrite<-Ptr;unfold Yl.
apply(YiCA _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yi6n input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz&Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End QcPD.
Module QcPE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb0 QZ QT Q2M QJo QbW QaF Qao Qb9 QRL Qpx QKH QQ Qjy Qai Qaq QJ QbD Qab Qly QaK QN QG QCI QAR Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qqh QaU QcOD QRh QaQ QcPC QcPD QcP3 Qac QbE Qah QcNK QcM6 QbM QY.
Definition YiFj {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yj e=Yj a ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->forall x p ls rt r z,reached(Ydw(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Lemma YiFk base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 -> ((base=ev/\off=112) \/ (base=msg/\off=32/\Yhyt a msg/\ (exists owns,Y7 a bs tx msg fence first owns) /\YiFj a ev rec msg)) ->Yl u base off=Yl a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY a(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6o input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9n input ctxt s0 k lower a u e e ev rec YgC(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6p a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:YSY ev base off).
{ destruct Mode as[Ptr|(-> & -> &Root&_)];[left;exact Ptr|right;exact(Yhyv a msg Root)]. }
refine(YiFh base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> &_&_&Writer)].
2:{ intros x p ls rt r z At(Ix&Slot)Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(YiFi input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiFM base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(YiAf input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Body Run))Run)as(child&cr&cm&_&_&_&_&_&_&_&RootKeep&Parent&_).
destruct Mode as[(-> & ->)|(-> & -> &_& (owns&R) &_)].
- exact Parent.
- exact(RootKeep Quiet a(proj1 Ma)Site Path bs tx msg fence first owns R).
Qed.
Lemma YiFl input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(YiFk ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2(or_introl(conj eq_refl eq_refl))).
Qed.
End QcPE.
Module QcPF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbS6 Qb0 QZ QT Qp6 QU Q2M QJo QcLn QbW Qcl QaF Qaa Qao QaG QaU QsF Qml QQ Qjy QbS5 Qac Qbm Qaq QJ Qab Qcy Qly QaK QkQ QN Qat Qau QCI Qak QAR Qbmx QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiFm {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v:mapped y ->YF y ev ->YH ev ->YkA y bs pl rows n bo arr tx log builder msg fence first ev ->Ya y(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,y)=(Some(panSem.Return v),z) ->Yl z msg 32=Yl y msg 32.
Proof.
intros Mx Act Fr(a&b&RM& (fl&Rows) &Links)Key Run.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyQ y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yl y msg 152=Word(Yq peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya9 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low&Span&Top).
assert(Away:Yav(fun c len=>c=fence/\len=w2n first-w2n fence)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(YgxA y z ev hp a addr v fence(w2n first-w2n fence)Mx Act(conj(Ycn y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run Low Span Top(proj1(YfK _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YiFn(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->YZ s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P) ->forall site x args p ls rt,reached(Ydw(Yh f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yl t msg 32=Yl x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(Yi6p s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
subst f0.
pose proof(YgAK s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yg9y wcall wcx(Yhu op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9v _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5S op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5R op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Yg9v _ _ _ Here eq_refl))as(Px&Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yo0 x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiFm(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4W(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Import QbE Qqh Qpx QcPE Qai QG Qah QbM QcM6 QY.
Definition YiFo {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yj e=Yj a ->forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->forall x p ls rt r z,reached(Ydw(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Lemma YiFp input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->YiFo a ev rec msg ->YiFj a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args(YJg f Wm Ne Nw)Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFn a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPF.
Module QcPG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuQ QbS6 Qb0 QZ QT Qp6 QJo QbW QaF Qao Qb9 QzK Qfo Qah QaU Qpx QsF QQ Qjy QbS5 Qac QUF QcM8 QcM7 Qai Qaq QJ Qab Qaj QcOt QcP7 QcPF QY QaK QN QG QCI Qak QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Theorem YiFq(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->YZ s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yse(YeI op)e P ->forall site x args p ls rt,reached(YeI op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yl t msg 32=Yl x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgAK s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgRe op Op)as(Cut&Only&Scan&_).
destruct(Yg9y wcall wcx(Yhu op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9v _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:Yse(YMA op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi72 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi74 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Yg9v _ _ _ Here eq_refl))as(Px&Kx).
destruct(Yi77 s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yo0 x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiFm(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4W(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Definition YiFr {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YiEc h op ev rec root 32 site f args.
Lemma YiFs input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->YiFr a op ev rec msg ->YiFV a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
pose proof(YTc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor&Order&Ix&Handles).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFq a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPG.
Module QcPH.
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
Import QXm QDd QQ QJ QN Qae Qar.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
  Lemma YiFt {F}(s t:state 64 F)ret q:mapped s ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->YZ z/\(exists hp,Yn z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q) ->memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>YZ z/\(exists hp,Yn z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(Y4m s t ret P M Run _(fun x H=>proj1 H)_ Code))).
- intros x y G _ _ H;unfold P,YZ,YaI,Yn in*.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y(hp&stop& [H T Al[Lo Hi]_ _ _ _ Keep] &Keys&_) ((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) & (v&V&Fit) &Eq).
unfold Yn in H,V;rewrite H in Ptr,V;injection Ptr as<-;injection V as<-.
split.
+exists stop,fp,sp;split.
*unfold YaI;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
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
Import Qbd4 Qb0 QZ QT Qp6 QU QkX QDd Qav QbW QaF Qaa Qao QzK QbE Qah Qgo QcLl QcM6 QaU Qpx QcLD Q0f Qqh QsF QQ QbM Qac Qai QbFd Qaq QJ Qab Qaj Qbaj QcPH QcPF Qly QY QaK QN QG QCI Qak QAR QIU Qhv Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb9 Qjy Qbo QyV Qfo Qbd7 QUF QcPG QcOt.
Lemma YiFu mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (((op=244 \/op=250) /\YfX op=f0/\mark=YgC) \/ ((op=241 \/op=242) /\Yax op=f0/\mark=Yb5)) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Shapes:forallb(YaF(Yi3q op)outside_price)(functions guestAst)=true/\ excludes_site(Yi3q op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3q]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Yk2 x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ Ya x(Yhu op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(YgaY op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(Ygao op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPs x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi3e en z ex(proj1 Mx)Run). }
refine(YiFt en z rv(msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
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
pose proof(Yi1 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(YgUs input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body)as(Keep&_).
pose proof(Yi5N input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Yo0 x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) (Yi1 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.
Definition YiFv {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yj e=Yj a ->forall site args,YN site(strlit "ext_code_of")args ->forall x p ls rt r z,reached(Ydw(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yl z msg 32=Yl x msg 32.
Lemma YiFw input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->YiFv a ev rec msg ->YiFo a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFu YgC input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low(or_introl(conj Op2(conj Lf eq_refl)))Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
Definition YiFx {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->YN site f args ->YiEc h op ev rec root 32 site f args.
Lemma YiFy input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->YiFx a op ev rec msg ->YiFr a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFu Yb5 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low(or_intror(conj Op(conj eq_refl eq_refl)))Me En Fr Gap Ex Arena Layout Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
End QcPI.
Module QcPJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb0 QT Qod Q2M QbW QaF Qao QzK QbE Qah QcM6 Qpx QsF QQ Qac Qai QJ Qab Qaj Qbaj QcPI Qly QY QaK QN QG Qak QAR QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QZ QLK QaU QP4 QUF QcOt Qfo QyV Qb9 Qjy Qaq.
Lemma YiFz input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yl z msg 32=Yl x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(YgUr input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yis(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiG0 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->YiFv a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf);subst f0.
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(Ys8 a u e x z YgC _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFz input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YQw input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
Definition YiG1 {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->YiEc h op ev rec root 32 site f args.
Lemma YiG2 input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->YiG1 a op ev rec msg ->YiFx a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(YTc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(Ys8 a u e x z Yb5 _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFz input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YVq input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
End QcPJ.
Module QcPK.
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
Import QjI Qc1y Qc8Y QIP QFG Qbhx QT QU Qan Qgo QbM QxJ Qai QJ QgT QcOZ QnN QY Qbi QaK QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiG3 sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiE4 s bs tx key ->Ya s(strlit "addr")key ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YlP s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yem s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygr s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YhOb sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time(proj1 Ix)Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t/\YlP s t bs tx msg fence first sel).
{ refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>G u/\YlP s u bs tx msg fence first sel)D Visit(reached_root _ _)(conj(proj1 Ix)(Ypo s s _ _ _ _ _ sel eq_refl))_ _ _ _ Run).
- intros u v E(R&A);split.
+exact(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+exact(YiV s u v _ _ _ _ _ sel A(Ypo u v _ _ _ _ _ sel E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A)Fr;split.
+exact(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+refine(YiV s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(Yt7 u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
apply Keep;unfold YC in Cell;lia.
- intros en last v At Fr Ad(R&A)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(YoN s en tx 8 20 key Fr TxKey)as Ty.
pose proof(YoN s en bs 72 20 key Fr BlockKey)as By.
split.
+exact(proj1(Ygnc input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)).
+exact(YiV s en last _ _ _ _ _ sel A(YhYp sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)). }
exact(proj2 Pair).
Qed.
End QcPK.
Module QcPL.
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
Import QbYo QdA Q3e QDt QdZ Qe0 QbW QaF Qao QQM QEJ Qah Qgo Qfs Qsr QQ QbM Qbd Qac QxL QSp QXn Qai QJ Qaj QcOZ QRh QRY QY QN Qkl QZe QG Qkj Qad QcPK Qat QaQ Qan.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiG4 input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->forall addr,YmS ev rec addr ->Ye9 ev rec addr ->cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,Yhyt a root_msg/\addr=(root_msg+n2w 32)%w) \/ (w2n YG<=w2n bs/\exists owns ptr len,Y7 a bs tx msg fence first owns/\ owns ptr len/\w2n msg+176<=w2n ptr/\YC ptr len addr)) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(YXx Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(YfA bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygla Yz a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y4f stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiBB h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y37 a h en ev(YOK a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFL ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YC3 h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Yxg bs tx msg fence first en target(Ymo bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHx true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi44 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfq en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya8 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKd input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yt1 en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yt1 en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yt1 en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yt1 en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMB en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKQ en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg&RootRecord&EqAddr)|(Sponge&owns&ptr&len&R&O&Big&Cell)]].
+exact(YPK en z ev rec addr _ Fr Gap Above Q Stack High).
+subst addr.
destruct(Yhyu a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)as(Sponge&p&rs&count&b0&ar&lg&tag&f0&j&RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(Yhyv a root_msg RootRecord).
pose proof(YFL ev bs p rs count b0 ar tx lg tag root_msg f0 j a en(conj A RootIx)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Actual).
destruct(YiE5 input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j D Hit U P Get ltac:(lia)Sponge target Query Arg Actual)as(_&Kept&_).
exact(YZl z ev rec _ _ LowWord Stack(eq_trans Kept(proj2(proj2 Q)))).
+pose proof(Yi5g a en bs tx msg fence first owns R Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
destruct(YiG3(fun _ _=>True)input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re)as(_&Keep).
destruct R as(hp&_&_&_&_&_&HeapTop&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len O)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YC in Cell;change(w2n Yy)with scratchStart in HeapTop;lia).
exact(YZl z ev rec addr _ LowWord Stack(eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End QcPL.
Module QcPM.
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
Import QdA QZ QbW QaF Qaa Qao Qgo Qbd Qai QJ QRh QcPL QYe QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiG5 input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Yl u ev 112=Yl a ev 112/\forall root_msg,Yhyt a root_msg ->Yl u root_msg 32=Yl a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(YiG4 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(Y9b a ev rec Fr Gap St)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(Yhyv a root_msg RootRecord).
destruct(YWE a ev rec _ Fr Gap St LowWord)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End QcPM.
Module QcPN.
Import Qji QcP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QcI Qgz Qcp FrameIterationWork Qa4 QbN QaG Qbq QaR QaH Qai Qaz QJ QN QG Qap QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Lemma YiG6 input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YbH(dec_clock x)y j ->exists child rec parent prev rest,YaH x child rec((parent,prev)::rest) /\YF y parent/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\ Yei x y parent prev/\Yl y parent 112=Yl x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiF8 input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yei x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaH x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QcPN.
Module QcPO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qey QZ QT QaF QcR FrameIterationWork Qa4 QbT QrD QwC QeL Qaq QJ QVQ QN SiteTracker QRC Qa3 Q6y.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YiG7 {F} (s t:state 64 F)p:allcalls(strlit "op_dispatch")p=[] ->lreach p s Yz t ->False.
Proof.
intros Absent At.
pose proof(Yf2 _ _ _ _ _ _ At(conj eq_refl eq_refl:YN Yz(strlit "op_dispatch")[Yaq]))as Here.
now rewrite Absent in Here.
Qed.
Local Lemma YiG8 {F}(s t:state 64 F)g tail:lreach(If g Yahu tail)s Yz t ->eval s g=Some(ValWord(n2w 0)) /\lreach tail s Yz t.
Proof.
intro At;destruct(YdMx _ _ _ _ _ _ At)as[(Impossible&_)|(w&Guard&Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(YiG7 s t Yahu eq_refl Branch).
Qed.
Local Lemma YiG9 {F}(s t:state 64 F):lreach Yz s Yz t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&u&Edge&Rest)];[reflexivity|].
unfold Yz in Edge;inversion Edge;subst.
exfalso;exact(YiG7 _ _ YwR eq_refl Rest).
Qed.
Theorem YiGA {F}(s caller:state 64 F):lreach YR s Yz caller ->memory caller=memory s/\globals caller=globals s/\ (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygv s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq YeC Ybo))s Yz caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible&_)|(value&V&Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as<-.
set(ready:=YaX s)in*.
change(lreach(Seq YeC Ybo)ready Yz caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible&_)|[Selection|(next&_&Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(YiG7 next caller Ybo ltac:(vm_compute;reflexivity)Finish). }
destruct(YiG8 ready caller _ _ Selection)as(Done&RunGuard).
destruct(YiG8 ready caller _ _ RunGuard)as(Running&PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible&_)|(pc&_&Test)];[discriminate Impossible|].
destruct(YiG8 _ _ _ _ Test)as(_&ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible&_)|(err&_&Call)];[discriminate Impossible|].
pose proof(YiG9 _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(Ygv ready ev rec=1);unfold Ygv.
rewrite(Yayx ready false _ rec 32 Cur Done),(Yayx ready true _ ev 104 Ev Running);reflexivity.
Qed.
Lemma YiGB {F}(s:state 64 F)n:Ye5 s n ->n<=YazO -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygv s ev rec=1) ->exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 64=panSem.Word gas/\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(Yayk s n Potential)as(ev&rec&tail&Ev&Cur&_&Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=YHW s(ev,rec)+Yg1 s tail)in Rank.
unfold YHW in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(Yl s ev 64)as[gas]eqn:Gas.
unfold Ybn in Rank;rewrite Gas in Rank;unfold YazO in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End QcPO.
Module QcPP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd0 BBCopy QeO QcI QcPO Qem Qcl QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qbq QaR QaH Qaz QJ Qab Qjw Qpr Q1W QVQ QN Qap Qa3 QkE Q6y.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiGC {F}(x:state 64 F):= (exists n,Ye5 x n/\n<=YazO) /\ (forall ev,YF x ev ->YdK x ev).
Lemma YiGD {F}(x a:state 64 F):YiGC x ->Yj a=Yj x -> (forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ygv x ev rec=1) ->Yer a/\(forall ev,YF a ev ->YMg(memory a)ev=true) /\ forall op,~YgB5 a op.
Proof.
intros((n&P&Bound) &Al)Frame Ready.
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
destruct(YiGB x n P Bound Ready)as(ev&g&Ev&Gas&Cap).
rewrite Ybt in Gas;injection Gas as<-.
destruct(Al ev Ev)as(len&Len&Multiple).
rewrite Ybt in Len;injection Len as<-.
assert(Unique:forall e,YF a e ->e=ev).
{ intros e A;unfold YF in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold Yzr;apply andb_true_iff;split.
+now apply N.eqb_eq.
+now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(Ye2T x ev(Al ev Ev)Cap).
- intros op(e&A&Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.
Lemma YiGE {F}(x y:state 64 F)j:evaluate(YR,dec_clock x)=(None,y) ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->YiGC x ->Yer x/\forall op,~YgB5 x op.
Proof.
intros Run W NC Meter.
destruct(YDa _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiGD x x Meter eq_refl Ready)as(C&_&Safe).
exact(conj C Safe).
Qed.
Definition YiGF {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> ~YbH(dec_clock x)y j ->forall pc(op:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w op)) ->reached driver head Yz(Ybj(YaX(dec_clock x))pc) -> (List.In(w2n op)YgB3 \/w2n op=60 \/List.In(w2n op)Yn5) ->YiGC x.
Lemma YiGG {F}(start head:state 64 F)cut bs tx msg fence first Live:YiGF start head cut bs tx msg fence first Live ->Yi1E start head cut bs tx msg fence first Live ->Yi1B start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbH(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
destruct Writer as[In|(Range&Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(YiGE x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site(or_introl Range)))(w2n b)Failure).
Qed.
End QcPP.
Module QcPQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QaC QbO QbVc QbVd Qb2 Qas Qeu QkK QZ Qdv Qel Qaa QeG QQ QsB QcB Qqv Qbi QaK QN Qat Qau QayD Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiGH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->YbE s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YbX bs tx log bo arr floor -> (forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YQQ bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->YbE t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M((hp&old&fresh&warm&L) &Cat)Sub(Before&After&Arr&End&Low)Keys Dom Byte W.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,YQQ bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:Ydd s hp(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y(Sub b len B)Seg). }
assert(Lay:Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(YgJp s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(YgJn s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al(conj(N.le_refl _)Max)ltac:(apply Keys;cbn;tauto)ltac:(apply Keys;cbn;tauto)Dom Byte Keep)as(_&_&_&_&_&_&_&_&BG1&TG1&Block1&Tx1&Warm1&_).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj(Ylx s t hp hp _ _ Gr(N.le_refl _)Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h&parts&records&zones&os&fs&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybi s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(YhX s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:YcW t hp dir parts records zones).
{ refine(Yp7 s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)ltac:(apply Keys;cbn;tauto)_).
intros b len Piece a C.
pose proof(Yn1 _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvv s hp dir _ _ _ floor Lists Floor b len Piece).
unfold YC in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
split;[exact(Ylx s t hp hp _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeM7 s t hp hp r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Keep;[right|];assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(YeM7 s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(Ydo s hp index b len Ready Seg).
unfold YC in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End QcPQ.
Module QcPR.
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
Import QaC Q0J QbVc Qas Qdv QaF QQ Qac Qb5 QJ QcPQ QyO QcB QN QG Qae Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Theorem YiGI start a b:mapped start ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 64)) ->evaluate(Yz,a)=(None,b) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbX bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo((Reg&Links) &ev&rec&Fr&Small&Gap&Stack).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJm start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[split|exists ev,rec;auto].
- exact(YiGH a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(path_mapped _ _ _ _ M Site)Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(Yf1h a b bs tx msg fence first hp hp owns hp 0(w2n bs+72) (proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte(N.le_refl _) (or_intror _)_ Links).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Sub;left;left;right;right;right;right;right;auto.
+intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End QcPR.
Module QcPS.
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
Import QbVh Qgw QaF QQ Qac Qb5 QJ QyO QsB Qb4b QcB QN Qgu QG Qae Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Lemma YiGJ a b:mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall k,List.In k Yjb ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->memaddrs b=memaddrs a ->be b=be a -> (forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split.
- refine(YerC a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(YON a b bs tx msg fence first hp hp owns hp 0(w2n pl) (proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte Low(or_intror Prefix)_ Links).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros x Lw Hi _;apply W;lia.
Qed.
End Driver.
Theorem YiGK input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)a b op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Yk3 op ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->Yif start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->let L:=fun s=>(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s) /\Ycr s in L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L(Reg&Stack).
destruct(YgJw input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St&Keys&_&_&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(conj(YiGJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b(path_mapped _ _ _ _ M Site)Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End QcPS.
Module QcPT.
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
Import QsB QaC QhV QbO Qf7 Qb2 Qas Qeu Qag Qb4Z Qdv Qel QaF Qa7 Qayy Qzm QeG QQ Qac Qb5 QJ QyO QcB Qaz3 QvW QVG Qbi QaK QN Qat QG Qay Qby Qgr Qae QbEC Qco.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YiGL input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall hp,Yn s hp ->w2n hp<=scratchStart ->Ycr s ->Ycr t/\ (forall key,List.In key Yjb ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->let Live:=fun u=>(YbE u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u) /\Ycr u in Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Live((Reg&Links) &Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YHs s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YD bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlH;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(YON s t bs tx msg fence first hp hp owns(YD bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Ydd s hp owns items ->forall a,YiJ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YC in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(YerA s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcI s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YAq s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yer4 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Yn1 _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvv s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YC in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydo s hp ix b len Ready Seg).
unfold YC in C;apply W;lia.
Qed.
Theorem YiGM input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->let Live:=fun u=>(YbE u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u) /\Ycr u in Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(YiGL input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes D M0 Site _ Call Sub End Geo State).
intros hp H Max(ev&rec&Fr&Small&Gap&Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G&_) &_) &_).
destruct G as(h&old&fresh&warm&L).
change(YHs s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr&_&HeapMax&BL&TL&MF&Fst&Limit&Bs&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Geo as(_&_&_&TxEnd&Low).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlH;lia).
destruct(YLM input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y9d input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold YUZ;lia|lia].
Qed.
End QcPT.
Module Q2T.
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
Import QaC Qlz Qgw Qas Q8d Qdv QaF QQ Qb5 QJ QcPR QcPS QcPT QcB QN Qgu QG Qay Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P:= ((YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes/\Yaw s) /\Ycr s).
  Lemma YiGN(s t:state 64 F):Live s owns -> (forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Live s wide ->Live t wide) ->Yfm s t bs tx msg fence first.
Proof.
intros(((Tables&Packet) &Links) &Stack)Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(Yrm s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide(fun _ _ I=>or_introl I) (conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.
Theorem YiGO input ctxt s0 k a b(op:word 8)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) -> (Yk3 op \/w2n op=64 \/w2n op=92) ->Yif start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (YbE a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw a) /\ Ycr a ->Yfm a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(YiGN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(YiGK input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto)Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiGI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(YiGM input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes D M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))End Geo Init).
Qed.
End Q2T.
Module Q3Q.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QfJ QZ QT QU Qf6 QE8 QaF Qao QbT8 QaU QQ QNn Qbd Qaz Qcn QJ Qab Qaj Qlr QsB QcB Qkq QgH QN Qact QbFW Qap QLm Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Variables ev rec:word 64.
Let observe:=fun s=>G s/\Ya7 s ev rec.
Lemma YiGP s t:Yj t=Yj s ->observe s ->observe t.
Proof.
intros Frame((R&Links) &St);split;[split|].
- exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(Ycc s t Frame Links).
- exact(YiI s t ev rec(f_equal(@Yx F)Frame)St).
Qed.
Local Abbreviation keep:=(Yi0q bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem YiGQ s t op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->observe z) ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply YiGP with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz)).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YiGP with(s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R)Su).
Qed.
Theorem YiGR s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->eval s Yaq=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yl s ev 112=Word current ->Yl s current 32=Word target -> (forall x u v,reached Yz s(Yh guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(YiG Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaY s(n2w 71))in*.
eapply YiGQ;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct Yai0 as(cost&Route).
pose proof(Yd8q Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye1n en fin(n2w 71)YgEA(Yh guestFn_op_selfbalance)r observe(YiGP) (ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgEA(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YfZH _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St);exact(proj1 St).
- intros x y E;now apply YiGP.
- intros stmt x y o0 fuel Check Mx(R&St)Run0 Flow0.
destruct(Yub stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1&Keys&Low0).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr0&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom&_&Byte&_).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (fun p B=>Low0 p(N.le_trans _ _ _ B Max))R)St1).
- eapply YiGP with(s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Q3Q.
Module QcPU.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaF QaU Qbn QQ Qbd Qaz Qb5 Qcn QJ QaV Qab Q3Q QcB QgH QN Qact Qap Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YiGS(s:state 64 F)(byte:word 8)lower:=let entry:=YaY s(w2w byte)in forall steps dest fn args ret,Yge(w2w byte)dispatcher=Some(steps,Some(Seq(panLang.Call dest fn args)(panLang.Return ret))) ->reached Yz s(panLang.Call dest fn args)entry ->forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->YaZ res ->lower<=clock z ->L entry ->L z.
Lemma YiGT s t:Yj t=Yj s ->L s ->L t.
Proof.
intros Same(Reg&ev&rec&Fr&Small&Gap&Stack).
destruct(YiGP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto].
Qed.
Lemma YiGU s(byte:word 8)lower cost p r z:let en:=YaY s(w2w byte)in YiGS s byte lower ->Yge(w2w byte)dispatcher=Some(cost,Some p) ->YaEX p=true ->reached Yz s p en ->evaluate(p,en)=(r,z) ->Yah r ->lower<=clock z ->L en ->L z.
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
apply(YiGT u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _)in Exec;[destruct(_<=?_)in Exec|];injection Exec as _<-;reflexivity.
- apply(YiGT en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _<-;reflexivity.
Qed.
Theorem YiGV s t(byte:word 8)lower:eval s Yaq=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YiGS s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time(Reg&ev&rec&Fr&Small&Gap&Stack).
set(en:=YaY s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))YAT)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEY in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Yge(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(YlD _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
pose proof(YiG Yz s s t _(proj1 M) (reached_root _ _)Fetch Call)as At.
assert(Here:reached Yz s p en)by exact(Yd8q _ _ en(w2w byte)eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:Yah r).
{ destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t(w2w byte)k(proj1 M)Fetch Call W)as(y&j&J& [(rv&Ret&_)|(exn&h&Throw&_)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as ->_;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as ->_;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(YaP _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(YiGP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(YiGU s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz&next&cursor&Record&Low&Fits&Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->Yah o ->G y/\Ya7 y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as<- <-;exact(conj Gz Sz). }
destruct(YiGQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t(w2w byte)Fetch M Record Low Fits Own Room Transfer Call)as(End&S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End QcPU.
Module QiW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz Qgx QeO Qgw QcI QZ QaF Qcp FrameIterationWork Qa4 QbT Qam QaG QmH Qbq QaR QQ QaH Qkr Qac Qaz Qb5 QJ Qaj Qlr Qjw QQp Qpr Q2T QcPU QdX Qjx QcB QN Qap Qa3 Qco.
Import QoZ Qd0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiGW {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j ->YiFA x ->Yfm x y bs tx msg fence first) /\ (~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybj(YaX(dec_clock x))pc in ~Yfd a b ->List.In(w2n b)YfS ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc -> (~YPR a(w2n b) ->YbZ start y -> (YiFJ a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiFG a u bs tx msg fence first) /\ (~List.In(w2n b)Yo9 ->YoA bs tx msg fence first y))).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
  Definition YiGX(a:state 64 F) (op:word 8)lower:=forall wide:word 64->N->Prop,(wide=owns \/YPR a(w2n op) \/List.In(w2n op)Yo9) -> (forall p len,owns p len ->wide p len) ->YiGS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.
Definition YAV(s:state 64 F)lower:=forall a u(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=71 ->YnF owns a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->L a ->Yfm a u bs tx msg fence first.
  Definition YiGY(s:state 64 F)lower:=forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->~Yfd a op ->List.In(w2n op)YfS ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a(lower+1) ->L a -> (YPR a(w2n op) \/List.In(w2n op)Yo9) ->Yfm a b bs tx msg fence first.
Lemma YiGZ(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall ev,YF s ev ->Ybn s ev 16=0) ->YnF owns s ->YAV s lower -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->YH7(w2n op) ->~(w2n op=71/\YnF owns a) -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a(lower+1) ->L a ->List.In(w2n op)YfS ->YiGX a op lower) ->YiGY s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71/\YnF owns a))as[(Byte&Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(Yyu _ Writer)as(_&_&Ar&_).
assert(Info:~Yk3 op/\w2n op<>64/\w2n op<>74).
{ unfold Yk3;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr&Hash&Ne).
assert(Operands:forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(Yeqx a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:Yx a<>Yx s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
pose proof Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybn,Yl;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yl in*;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash(or_introl Writer)Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(YiGN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(YiGV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch(path_mapped _ _ _ _ M At) (Incl packet bytes Owned)Room(Leaf wide(or_intror Light)Incl)E Time Init).
Qed.
Lemma YiGa(start s:state 64 F)lower(I:state 64 F->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall ev,YF s ev ->Ybn s ev 16=0) ->YnF owns s ->YAV s lower -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->YH7(w2n op) ->~(w2n op=71/\YnF owns a) -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a(lower+1) ->L a ->List.In(w2n op)YfS ->YiGX a op lower) ->YiGW start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x) ->YiFK start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&Other).
destruct Lx as(Lx&_).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(YiGT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl(proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:YdU L s a(lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(YiGZ s lower M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.
Lemma Ymu {F}(Live:state 64 F->Prop)s a lower:YdU Live s a(lower+1) ->YdU Live s a lower.
Proof.
intros(x&Past&On&Time&Eq&Hist).
exists x;exact(conj Past(conj On(conj(N.le_trans _ _ _(N.le_add_r _ _)Time)(conj Eq Hist)))).
Qed.
End QiW.
Module QcPV.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QgL QaQ Qau QaT Qae.
Open Scope N_scope.
  Lemma YiGb {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:Y7 s bs tx msg fence first owns ->Ycj s other_bs other_tx msg f lo key ->Ycj s bs tx msg fence first key.
Proof.
intros(hp&_&_&_&P&_&_&_&Lower&Middle&Upper&End&B&T&_) (Al&Floor&X& (h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&Rest) &Held).
rewrite B in Bs;injection Bs as<-.
rewrite T in Ts;injection Ts as<-.
unfold Yn in H,P;rewrite H in P;injection P as<-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End QcPV.
Module QcPW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd0 BBCopy Qlz Qgx QeO QcI QaF Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR QaH Qkr Qaz Qb5 QJ Qjw QcPP QQp QoZ QiW QdX QN Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcPV Q9G QaQ Qab Qb3.
Definition YiGc {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->Live y ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->YbZ start x ->YoA bs tx msg fence first x -> (YbH(dec_clock x)y j ->YiFA x ->Yfm x y bs tx msg fence first) /\ (~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybj(YaX(dec_clock x))pc in ~Yfd a b ->List.In(w2n b)YfS ->~Ynd a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->YbZ start y -> (w2n b=240 \/w2n b=245) ->YiFJ a u(w2n b) ->YiB0 a u msg).
Lemma YiGd {F}(a:state 64 F)v:List.In v YfS ->~YPR a v ->~List.In v Yo9 -> (v=60 \/List.In v Yn5) /\~Yer a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v Yn5).
{ unfold YPR in Heavy;unfold YfS in In;unfold Yo9 in Outside.
unfold Yn5;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold YPR;tauto].
Qed.
Lemma YiGe {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop): (forall y,Live y ->exists owns,Y7 y bs tx msg fence first owns) ->YiGF start head cut bs tx msg fence first Live ->YiGc start head cut bs tx msg fence first Live ->YiGW start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns&Rt).
assert(Ru:Y7 u bs tx msg fence first owns)by exact(Ya4 y u bs tx msg fence first ltac:(rewrite End;reflexivity)owns Rt).
destruct(Trace msg Contract)as(b0&tx0&f&lo&K).
exact(YiGb u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(YiGd a _ Writer Heavy Outside)as(Range&Fail).
exfalso;apply Fail;exact(proj1(YiGE x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QcPW.
Module QmB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd0 BBCopy QeO QZ Qaqz QcPO QaF FrameIterationWork Qa4 QbT QaG QaX Qbq QaR QaH QJ Qab Qha QcPP Qpr QN SiteTracker QG Qa3 QkE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiGf {F}(s t:state 64 F):follows_route dispatch_edges YR s Yz t ->lreach YR s Yz t.
Proof.
intros R.
assert(L:lreach YR s YR s)by constructor.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct R as(q&u&D&Edge&R);injection D as<-;destruct(YdMv _ _ _ _ Edge)as[Step|(f&args&ls&rt&Bad&_)]; [pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_& ->);exact L.
Qed.
Lemma YHu {F}(start a x:state 64 F):code start=Yi ->reached QG.entry_call start Yz a ->Yj a=Yj x ->YiGC x ->Yer a/\forall ev,YF a ev ->YMg(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(YeW _ _ _ _ start a dispatch_iteration_route Code Site)as(iter&_&Route).
destruct(YiGA iter a(YiGf _ _ Route))as(Mem&Gl&Flag).
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ygv x ev rec=1).
{ unfold Ygv,Ybn,Yl;rewrite<-M,<-G,Mem,Gl;exact Flag. }
destruct(YiGD x a Meter Frame Run)as(C&S&_).
exact(conj C S).
Qed.
Definition YkO {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower+1<=clock x ->live_history Live head x ->forall a(op:word 8),Yj a=Yj x ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> (List.In(w2n op)YgB3 \/w2n op=60 \/List.In(w2n op)Yn5) ->YiGC x.
Lemma YiGg {F}(start head:state 64 F)lower bs tx msg fence first Live:YkO head lower Live ->YiGF start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (Ybj(YaX(dec_clock x))pc)op eq_refl Site Fetch Range).
Qed.
End QmB.
Module QcPX.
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
Import BBCall QbS8 BBCopy Qqa QcI QcOM QbS2 QbW QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QbE QpO Qbq QaR QaH Qbz Qkr Qai Qaz QcNG QJ QcOS QN QCW QG Qap Qar.
Import QcNQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiGh(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9i a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA0 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA4 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8c a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaH x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae a ev ->forall z,YiAW a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiDa a u ev rec ->YiDl a u ev rec ->YWP start a a u ev rec tail lower/\YiB2 a u.
Theorem YiGi input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YiGh start lower ->YiDb start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(YiDn input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End QcPX.
Module QcPY.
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
Import BBCall BBCopy QbwR QcPX QcOM QcOW FrameIterationWork Qa4 Qah Qbq QaR QQ QaH Qbz Qac Qai QJ QcOT QN QG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Theorem YiGj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YiGh start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(YiDq a u ev rec Ma Fr Gap Open)as Resume.
destruct(YiDt false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)as(_&_&Capture&Obs& (caller&V&Q&Fits&Fields) &Address&child&cr&msg&Act&C&Fc&G&L&Link&B).
split;[|exact Address].
refine(conj Obs(conj(YhFG caller u ev rec tail root stack Nest(proj1(proj1 Q))Fits(fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End QcPY.
Module QcPZ.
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
Import QgK QgV QaJ Qai QJ QN QG QmJ QcM5 Qb9 Qaq QT Qab QRL Qqh QbD QaF QAR Qah Qjy Qly QQ Qac Qrt QcNn QcNp QcNr QcLV QcNs QcNR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSx Qpx QaH Qbq QaR Qa4 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import Qla Q2M QJo QbSC Qcm.
Import QcM6.
Import BBCall BBCopy QgV QsT QaF FrameIterationWork Qa4 QcJk Qbq QaR QaH Qai QG QmJ.
Import Qac QQ Qah QN QJ Qab Qao QcK5 Qd0 Qqy QpO Qbz QcNL QbM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiGk input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi6l start lower ->Yna start lower ->YiC1 start lower ->YiC0 start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold Yo9 in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YX5 x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMF(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY a(n2w(w2n op))) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6o input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9n input ctxt s0 k lower a u e e ev rec YgC(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6p a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY a(n2w(w2n op))) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiC9 input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiCB _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6p a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(YiC7 start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)as[Ok|(z& (en&mid&Reach&ReturnG&Quiet&Origin&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiB5(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_introl Quiet)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(intuition congruence)Ex(fun _=>conj Quiet(conj Origin Operand))ltac:(intro Contra;contradiction)).
Qed.
End QcPZ.
Module QcPa.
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
Import QbZ5 QbZg QbZ1 QbYJ Qbi9 QbiB QdA QZ QT QaF Qaa QfB QaG QbE Qah QaM QQ Qbz Qac Qai QJ Qab QY QN SiteTracker QG.
Import SourceSemantics Parameters.
Import QcL7 Qzy QbEy Qah QG QgZ QbiC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Theorem YiGl input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YuX s ev rec ->Yae s ev ->Yl t ev 112=Yl s ev 112.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k s D Site)as(block&Hb&Floor).
rewrite Bs in Hb;injection Hb as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(Ygo4 input ctxt s0 k Yz s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root Yz s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YLc input ctxt s0 k Yz s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTO input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3O input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log(fun h' mid H E Path=>Y2o input ctxt s0 k Yz s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2&_&_&_&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QcPa.
Module QcPb.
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
Import Qjc Q3r Qiv QbW QVM QaF Qao QbE Qah Qzy QbEy QUh QQk Qkg QcNS QQ QbM Qbd Qac Qai QJ QY QN QKi QG QRY QYe Qe0 QZ Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiGm input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YTD a ev rec ->Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YCf)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(Y9b a ev rec Fr Gap St)as(_&Hand&_).
pose proof(YcS a ev rec St)as Floor0.
refine(YXx Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:YoG h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YUk h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yl t ev 112=Yl h ev 112).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(YiBR input ctxt s0 k _ YBy h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- exact(YiBR input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiBU input ctxt s0 k _ YAs size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
destruct(Y9b t ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yl in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite<-Slot.
Qed.
End QcPb.
Module Qqw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR QbSC QgK BBCopy QcI Qq2 QsT QcJo Ql9 QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaG QbE Qah QaJ Qcm QUh QcNd QgZ QcL1 QcNT QcJn QcK5 QcJk Qbq QaR QQ QaH Qkr Qac Qai Qaz QJ QdX QN QZe QCW QG Qap Qpy Qm9 QfE Qar.
Import Qd0 QcPa QRY QcPM QcPb QZ Qkg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiGn input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->Yrp start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->YPR a(w2n op) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->qbb a ev rec u/\ (~List.In(w2n op)Yn5 ->Yl u ev 112=Yl a ev 112).
Proof.
intros D start U P Warm(Self&Log&Destr&Transient&Storage&Writes&Core)head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u/\Yl u ev 112=Yl a ev 112) ->qbb a ev rec u/\(~List.In(w2n b)Yn5 ->Yl u ev 112=Yl a ev 112))by(intros(Q&Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E&Buf)|(I&Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(YiG5 input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(YiBC input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(Yi3S input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(YiGl input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(Yhz8 input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap(Yi2Q input ctxt s0 k a ev rec D Site Tab)). }
exact(Yhys input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap(Yi2Q input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(YhzC input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(YhzB input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&aa&ak&Linked&_).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yhz9 input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Ypc bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof Ex as((Act2&_) &_).
unfold YF in Act,Act2;rewrite Act2 in Act;injection Act as<-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yi03 input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap(Yi0A input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(YiBY _ _ _ Warm(YiBZ _ _ _ Core)Acc head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(YiGm input ctxt s0 k lower a u ev rec(w2n b)D U P Site ltac:(tauto)Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiBT input ctxt s0 k lower a u ev rec(w2n b)D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBa[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl))head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YiGm input ctxt s0 k lower a u ev rec 59 D U P Site(or_intror(or_intror eq_refl))Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiBV input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBa[60;59]_ _ 60 Warm Core(or_introl eq_refl)head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YiBv input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(Yi35 _ a u ev rec l(w2n b)M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Ex Logs Pb Arena Buf Body).
Qed.
Lemma YiGo input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->Yrp start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->YPR a(w2n op) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->YdO a u ev rec/\Yae u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(YiGn input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End Qqw.
Module Qqc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QhZ QgK BBCopy Qn7 QcPY QcPX QcOM Qaw QbW QaF FrameIterationWork Qa4 Q5T QbT Qah Qcm QQ QaH Qbz Qkr QhM QcO0 Qai Qci QcPZ Qaf Qaq QJ Qjw QcKG QQp QdX Qqw QY QN QgU QG Qm9 QfE Qqy Qrh Qqi Qar.
Import QoZ QbN Qkg QpO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma YiGp input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YT5[60;59]start lower ->YCe start lower ->YA5 start lower ->YiC0 start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiBX _ _(YiBZ _ _ _ Core))as Calls.
exact(YiGk input ctxt s0 k lower D U P(Yi6z _ _(Yi8L _ _ Calls))Head(YiCX input ctxt s0 k lower D U P Calls Head(YiFR _ _ Paid) (YiFS _ _ M Paid) (YiDd input ctxt s0 k lower D U P Head Cr(YiGi input ctxt s0 k lower D U P(YiGj input ctxt s0 k lower D U P))))).
Qed.
Import Qd0 Qcp Qbq QCW QaR Qap Qaz Qkr Qam QbE Qao QcI.
Definition payment_rejected(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->YZ(dec_clock x) ->List.In(w2n op)Yo9 ->~YiFJ a u(w2n op) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Lemma YiGq input ctxt s0 k head lower bs tx msg fence first Live:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Yna start lower ->Yrp start lower ->YiC0 start lower ->Yg9d start lower/\payment_rejected start lower ->YiFK start head lower bs tx msg fence first Live ->YiFD start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch(Dispatch&Reject)Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop&Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass&Other).
pose proof(YCD(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yyu _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yer(dec_clock x)))by(intros[I _];contradiction).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:YZ a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl(reached_trans _ _ _ _ _ _ At(Ycl head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg4i(w2n fp)(globals(Ybj(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4h start s p lower M(Yac _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4p _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(YPR a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New&Outside).
destruct(classic(List.In(w2n b)Yo9))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaH x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qkg.qbb a ev rec u \/QpO.YWP start a a u ev rec tail lower/\ YiFF a u bs tx msg fence first).
{ destruct(classic(YiFJ a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec(YeA x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yer(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YPR;do 7 right;left;exact(conj(eq_sym Q)C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(YeA x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_&_&Tag&_).
destruct(proj1(Kind fresh(proj1(proj2 Cu)))Tag)as(Create&Address).
exact(YiFH a u bs tx msg fence first Address(New Create)parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(Yi0s u(Yks(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(YiFI start a u lower bs tx msg fence first ev rec tail root stack(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest Step Pass(Yi0s x a bs tx msg fence first eq_refl Keys)). }
pose proof(YiGo input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YeA x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out&Obs) &_).
pose proof(proj1 Out)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0s u(Yks(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yi0l bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Nest Et Ct Obs Pass(Yi0s x a bs tx msg fence first eq_refl Keys)).
Qed.
End Qqc.
Module Qki.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QZ QbN Qjw Qm2 QgL Qa3.
Open Scope N_scope.
Definition YjA {F} bs tx msg fence first(s:state 64 F)ev:=exists pm addr,Yl s ev 112=panSem.Word pm/\Yl s pm 32=panSem.Word addr/\ (YcG bs addr \/Ycj s bs tx msg fence first addr) /\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
  Definition YtU {F}(s:state 64 F)ev rec tail:= (Yl s rec 16=panSem.Word(n2w 2) /\Yl s ev 112=Yl s rec 40) \/exists(p:word 64)r m pm,List.In(p,r)tail/\Yl s r 16=panSem.Word(n2w 2) /\ Yl s r 40=panSem.Word m/\Yl s ev 112=panSem.Word pm/\ w2n ev+280<=w2n(pm+n2w 32)%w/\Yl s pm 32=Yl s m 32.
Lemma YuP {F}(s:state 64 F)bs tx msg fence first ev rec tail:YaH s ev rec tail ->YoA bs tx msg fence first s ->YtU s ev rec tail ->YjA bs tx msg fence first s ev.
Proof.
intros C Keys[ (Tag&Pointer) | (p&r&m&pm&I&Tag&Slot&Pointer&Gap&Same) ].
- assert(M:exists m,Yl s rec 40=panSem.Word m).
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
End Qki.
Module QcPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qf6 QbW Qwi QRI QEL Qwf QaF Qaa Qao QaU Qxe Qbn QQ Qbd Qaz Qaj QYe QlW QN Qap Qkj QSk QLZ QfN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Definition slot_state {F}(origin x:state 64 F)ev rec:=YaB x ev rec/\Yl x ev 112=Yl origin ev 112.
Lemma YiGr {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(YeA x y ev rec D S)|].
unfold Yl;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YiGs {F}(s t:state 64 F)ev rec op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->slot_state s z ev rec) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(Y9b s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yl;fold a.
set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma YiGt {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YaB t ev rec/\Yl t ev 112=Yl s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(Ye0c s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev&R&Empty&Placed) &Bank&Record).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0Y s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Bound;apply Keep;right;rewrite Yo by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem YiGu {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaB t ev rec/\Yl t ev 112=Yl s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YaB x ev rec/\Yl x ev 112=Yl s ev 112).
refine(Ye0b ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(YeA x y ev rec D S)|].
unfold Yl;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(Y1r stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(Y9b x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(Yf8w stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Good)Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(YiGt x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.
Lemma YiGv {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->slot_state origin t ev rec.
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
apply(YiGr origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(YiGt en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans K W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YiGw {F} exchange(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w(YMy exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YMy exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(Ye1r exchange)as(Route&Look).
apply(YzX en z _ _ _(fun x=>slot_state s x ev rec)r Route Look eq_refl M(fun x y=>YiGr s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange; [refine(Ye1W ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye1V ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:slot_state s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YiGr s x y ev rec) |exact(fun x y a b i j sp r=>YiGv s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split; [exact(Y1r stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(Y9b x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(Yf8w stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Fw)W)). }
exact(YiGs s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.
Theorem YiGx {F}(s t:state 64 F)ev rec b:144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 112=Yl s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(YiGs s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGu b(YaY s(n2w b))z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End QcPc.
