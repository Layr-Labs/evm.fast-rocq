From Candidate Require Import ProofBatch0009 ProofBatch0014 ProofBatch0035 ProofBatch0096 ProofBatch0107 ProofBatch0022 ProofBatch0036 ProofBatch0083 ProofBatch0006 ProofBatch0000 ProofBatch0021 ProofBatch0059 ProofBatch0070 ProofBatch0067 ProofBatch0054 ProofBatch0002 ProofBatch0007 ProofBatch0018 ProofBatch0058 ProofBatch0084 ProofBatch0089 ProofBatch0046 ProofBatch0045 ProofBatch0004 ProofBatch0057 ProofBatch0024 ProofBatch0099 ProofBatch0025 ProofBatch0043 ProofBatch0062 ProofBatch0013 ProofBatch0098 ProofBatch0010 ProofBatch0023 ProofBatch0063 ProofBatch0034 ProofBatch0086 ProofBatch0121 ProofBatch0040 ProofBatch0012 ProofBatch0085 ProofBatch0001 ProofBatch0003 ProofBatch0039 ProofBatch0055 ProofBatch0090 ProofBatch0092 ProofBatch0081 ProofBatch0011 ProofBatch0056 ProofBatch0075 ProofBatch0026 ProofBatch0042 ProofBatch0095 ProofBatch0080 ProofBatch0047 ProofBatch0097 ProofBatch0053 ProofBatch0044 ProofBatch0076 ProofBatch0064 ProofBatch0082 ProofBatch0091 ProofBatch0069 ProofBatch0065 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0118 ProofBatch0100 ProofBatch0120 ProofBatch0077 ProofBatch0073 ProofBatch0032 ProofBatch0028 ProofBatch0052 ProofBatch0049 ProofBatch0051 ProofBatch0072 ProofBatch0101 ProofBatch0110 ProofBatch0106 ProofBatch0108 ProofBatch0066 ProofBatch0111 ProofBatch0038 ProofBatch0041 ProofBatch0078 ProofBatch0037 ProofBatch0093 ProofBatch0103.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcMK.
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
Import Qbf QgP Qwd QNU Qbty Qcz QOi QBu QT Qqn QkW Qcq Qaa Qao Qcd Qbp QV6 QDV Qbm QsP Qqf QAF QQ QjG QfH Qbd Qfd Qac Qbe7 Qaq QJ QbD Qaj Qbv QlN QN Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbO3.
Import ListNotations.
Definition Yi70 op:=before_mark YrV(YeD op).
Definition Yi71 f:=YgRN f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma Yi72 op:op=241 \/op=242 ->Yjs Ynx(effect_function Yi71 5)(Yi70 op)=true/\ checked_sequence_spine YrV YhA1(YeD op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem Yi73 {F} op(e y o:state 64 F)ev rec r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(YeD op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(Yi70 op,e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(Yi72 op Op))as Check.
refine(YBq _ e Q T _(YpQ _ _ Q T Yi71 _ M 5)M Ynx _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(YgZ YrV _ _ _ _ _ _ _ _(reached_root(YeD op)e)At Here)as(q0&R0&Call0).
unfold Yi71,YgRN in B;repeat rewrite andb_true_iff in B;destruct B as((B&Ng) &Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YE9,cc_bnd,Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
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
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers q0 f args ltac:(rewrite Wr;reflexivity)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+rewrite Ga in Ng;discriminate Ng.
+exact(Writers q0 f args ltac:(apply orb_true_iff;right;exact Ia)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(Yfwz _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfwk x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma Yi74 {F} op(e x o:state 64 F)ev rec site: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(YeD op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->reached(YeD op)e site x ->YrV site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(YfM _ _ _ _ _(sequence_spine_path YrV YhA1 expansion_closed _(proj2(Yi72 op Op))e x site(proj1 M)At Mk))as(y&Run&Same).
exact(rjbL_data o y x ev rec(eq_sym Same)(Yi73 op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End QcMK.
Module QcML.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT Qav Qao Qgy Qbo QbE QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd7 Qbl Qac Qab QcLC Qak QCE Qbd6.
Import QG QbO.
Import SourceSemantics Parameters.
Import extra.
Import QNl QcLE.
Import QOQ.
Import QcLF QbS8 QkW.
Import QcLG Qqf QbO.
Import QcLr Qqe QLX QbS7 QsJ ReachKey Q0g.
Import Qwd Qzr QfE QWy.
Import QcLt QNU.
Import QIs Q0p Q1D Qbty Qcz Q5u Qwb QaY.
Import QcMI QT2.
Import QiP Qir QzK QcMJ.
Example sender_skip_expansion:excludes_site sender_site YgRL(discard "extend_memory"[Y35])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi75 op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yi ->reached QG.entry_call start(Yh(Yax op))e -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeD op)e(Yi6w op)m ->rjbL o ev rec m ->Yi54 m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi6w op)m site x ->sender_site site=true ->Yd2 x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi6w in Tail,At.
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(YfB _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaS _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Ydi m u None(strlit "extend_memory")[Y35]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgZ Yb4 _ _ _ _ _ _(strlit "extend_memory")[Y35]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YO5 m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Ysz start en C Hit)as(amount&Arg&Small).
destruct(Yqm en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&_&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Py:Yi54 y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(YFy ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(Yi55 ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(Yi6y op Op)as(_&_&Spine&_&Check).
destruct(YfM _ _ _ _ _(Q5u.binding_spine_path sender_site YgRL sender_closed _ Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YI _ _ _ _ E Mm)as Mu.
destruct(Yi6z ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad)Run)as(_&It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YiT t x _ _ _ _ _ _ _ _ _ _ _ _ It(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QT2.reached_byte_order _ _ _ _ Rest).
Qed.
End QcML.
Module Q0Q.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT Qav Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd7 Qab QcLC QCE Qbd6.
Import QbO.
Import SourceSemantics Parameters.
Import extra.
Import QNl QcLE.
Import QOQ.
Import QcLF QbS8.
Import QcLG QbO.
Import QcLr Qqe QLX QbS7 ReachKey Q0g.
Import Qwd QWy.
Import QcLt QX4.
Import QIs Q0p Q1D Qbty Q5u.
Import QcMI.
Import QcMJ QRG QcML QcMH QcMD.
Example cc_no_alive:excludes_site alive_call YXH(YeD 242)=true.
Proof. vm_compute;reflexivity. Qed.
End Q0Q.
Module QcMM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT QU Qao Qgy QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd7 Qac Qab QcLC QCE Qbd6.
Import Qad QG QbO.
Import SourceSemantics Parameters.
Import extra.
Import QNl QcLE.
Import QOQ.
Import QcLF QbS8.
Import QcLG QbO.
Import QcLr Qqe QLX QbS7 QsJ ReachKey Q0g.
Import Qwd QWy.
Import QcLt QNU.
Import QIs Q0p Q1D Qbty Q5u.
Import QcMI.
Import QcMJ QRG QcML QcMH QcMD Q0Q Qbc5 Qbc4 Q5O QZ QbOP QaG QyO QSv Qb9q QjC Q2Z.
Definition Yi76(op:N)(h x:S)ev(bs:word 64)tx:=exists pm addr,Yj h ev 112=panSem.Word pm/\ (if op=?241 then Yj x pm 32=panSem.Word addr else Yfxz ev(pm+n2w 32)%w/\Yj h pm 32=panSem.Word addr) /\ (w2n addr+20<=w2n bs \/ (w2n Yy<=w2n addr/\w2n addr+20<=dimword 64) \/YdaF true x tx addr).
Lemma sender_runtime op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YE h ev ->reached(YeD op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd2 x bs pl rows n bo arr tx log builder msg fence first ->Yi76 op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Cell&Key).
pose proof(binding_spine_path sender_site YgRL sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgXK h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeD op)=Some args).
{ rewrite(YgXQ _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVd]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVd in Av;cbn[eval]in Av;rewrite(Ybh _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
change(Yj x pm 32=panSem.Word addr)in Cell;unfold Yj in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
change(Yfxz ev(pm+n2w 32)%w/\Yj h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe&Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(Ygl x bs tx addr(proj2(proj2 Ix))(YddD x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YS9 x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QcMM.
Module QcMN.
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
Import QaC QaD Qlt QbWm QZ QT Q70 Qp0 QU QCV Q0t Q59 Qcq Qaa Qao QQ Qha QF0 QYh QyU Q3T Qbn QadC Qab Qaj QzY Qbv Qae0 Qbl Qbi QYZ QaQ QN Qar Qau QaT Qc2 QiN QxZ Qae Qak Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y0o(s t:S)ev bs tx msg fence first:=Ymi s t ev msg/\Yfk s t bs tx msg fence first.
Lemma YIy(s t u:S)ev bs tx msg fence first:Y0o s t ev bs tx msg fence first ->Y0o t u ev bs tx msg fence first ->Y0o s u ev bs tx msg fence first.
Proof.
intros(C&R)(D&T);exact(conj(YqY s t u ev msg C D)(YqH s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame(s t:S)ev bs tx msg fence first:Yl t=Yl s ->Y0o s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal(@memory _ _)E:memory t=memory s).
- intros owns R;exists owns;split;[exact(YhI s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem Yi77(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YxS s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y0o s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yq a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybs).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdEN s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdB2 s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdEP s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YA;lia].
apply(proj1(YfH(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcF s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yrg s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf3L s t bs pl rows n bo arr tx log builder msg fence first O warm_fields(Build_record_table 152 20 24 4)a hp key value ret RO BsR TxR MsgR(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(_&_&_&_&_&_&_&Post&_).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem Yi78(s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Yga s child rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->YxS s(Y8(memory s)child 168)addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Y0o s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycm s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybs s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Yga en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YoT s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybs).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YIy s en t child bs tx msg fence first(pass_frame s en child bs tx msg fence first eq_refl)_).
refine(YIy en fin t child bs tx msg fence first _(pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(Yi77 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M(YoT s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Rel eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yi79(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->YxS s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Y0o s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y8X s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
refine(YIy s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YIy en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
exact(Yi78 en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(YoT s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Addr Key Run).
Qed.
Theorem Yi7A(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdEt s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YU1,s)=(None,t) ->Y0o s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdEv s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
apply(YIy s mid t ev bs tx msg fence first).
{ destruct(Ydi s mid None _ _ C)as(pc&ls&rt&rv&z&Enter&Body&Frame&_).
destruct Live as(_&_& (Ev&_) &_&a&b&RM&_).
exact(YCY s mid ev bs pl rows n bo arr tx log builder msg fence first RM(Y5N s z mid ev(Yi5D ev Fr s z _ _ pc ls rt rv(or_introl eq_refl)M Ev Enter Body) (YPv z mid ev(f_equal(@Yx _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(Yi79 mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QcMN.
Module QcMO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qwd Qbd8 Qbd6 Qcz Q5u QIk QZ QT Qp0 QU Qaa Qao Qcd QAE Qbz QT2 QQ QaMl Q0g QF0 QbFe Qac QcMN QyU QbFf Qaf QJ Qab Qaj Qbl QN Qado QCE Qak Qco.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi7B(s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Yle s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdEz name,s)=(None,t) ->Y0o s t ev bs tx msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdF0 s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y8X s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:Yga en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(YoT s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(YIy s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YIy en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
refine(Yi78 en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp&fp&top& (Hp&_) &_) &_).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi7C(u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->Yle u ev rec root bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Y0o u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y9H \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y9H,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:Yfs body en addr).
{ destruct B as[->| ->].
- apply(YdDt en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YCR(Yh guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 Mu)Ev(YzP[]0 eq_refl) (Yw9[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YhB body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdDu en t body r B(proj1 Mu)Run)as G.
apply(YCY u t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(Yi5B ev Fr addr i Range);cbn in In;intuition lia.
Qed.
Lemma Yi7D(x y:S)ev bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Y0o x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(Yi5A x y bs tx msg fence first owns R D B).
+intros;now rewrite(f_equal snd E:globals y=globals x).
+intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem Yi7E op(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Yle x ev rec root bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s(Yhs op)(ev+n2w 240)%w ->evaluate(YgaE op,s)=(None,t) ->Y0o s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x/\Y0o s x ev bs tx msg fence first).
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y E(Jx&H);split;[exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Jx)|exact(YIy s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(YgaF op Op)as(_&Checked&Keeps).
refine(YdEb(YgaE op)s P(Yhs op)(ev+n2w 240)%w Same(YfZA op)YfZB _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl))Word Run).
- intros q Q x y At(Px&W)Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(YdA _(Yb2 5)q Read x y None(YJ _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YIy s x y ev bs tx msg fence first W(Yi7D x y ev bs tx msg fence first Data D B))].
+assert(Orig:q=YdEz(Yhs op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(YfZ8 x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E)|exact(YIy s x y ev bs tx msg fence first W(Yi7B x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At(Px&W)Key Enter E.
unfold YfZB in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb2 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YIy s x y ev bs tx msg fence first W(Yi7D x y ev bs tx msg fence first Data D B))].
+apply bool_decide_spec in Charge;split;[|exact(YIy s x y ev bs tx msg fence first W(Yi7C x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_introl Charge)Px Enter E))];eapply Ydd4;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;split;[|exact(YIy s x y ev bs tx msg fence first W(Yi7C x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_intror Cost)Px Enter E))];eapply Ydd4;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Yi7F op(s x:S)goal ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yle s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhs op)(ev+n2w 240)%w ->reached(YMl op)s goal x ->price_site goal=true ->Y0o s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YgaF op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfM _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(Yi7E op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YIy s t x ev bs tx msg fence first Jt);apply(Yi7D t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QT2.reached_byte_order _ _ _ _ At)].
Qed.
End QcMO.
Module QcMP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd9 Qwd Qbd8 Qbd5 Qbd7 Qzr QT Qp0 QU QkW Q0t QDS Qbc QLX Qav Qan Qaa Qao QAE QfE QaJ Qgy Qbo QOQ QcLE QsJ QEZ QQ Qa9 Qac Q1D QcLt Qai Q3T Q8v QbFf Q82 Qaq QJ Qab Qaj QN QG QCE Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition scratch_below(s:S)(rec:word 64):=exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.
Lemma Yi7G(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:Yga s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_& (fp&sp&_&G&_&H) &_);exists sp;auto.
Qed.
Lemma Yi7H op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yga mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd2 mid bs pl rows n bo arr tx log builder msg fence first ->YdEt mid ev val ->YdcR mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi4z bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya4 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaS _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YU1,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yga5 _ _ _ _(proj1(proj2(YgaD op Op)))Mu R Mark)as(-> & ->).
destruct(Ydcd g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (YoT mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiT mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (YdcS mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YWZ mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgaD op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
split.
{ apply(Yi7G u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(YdEx g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (YoT mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YWZ mid g _ _ eq_refl Placed)Dl(Project 1)Gate). }
refine(Yi50 u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi7I input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhs op)(ev+n2w 240)%w ->Ysf(YeD op)z P ->reached(YeD op)z(YgaC op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhs op)]Yjn ls rt ->reached QG.entry_call start Yjn(set_locals ls(dec_clock s))) ->reached(YgaC op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->scratch_below x rec/\Yi4z bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya4 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgaC,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiT s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yga5 _ _ _ _(proj1(Yga6 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
split;[exact(Yi7G s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(Yi50 en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yjn,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YoT x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdEu en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdEn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3F input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi7H op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiT y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YWZ y mid ev rv eq_refl Placed)(YdcS y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi7J input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeD op)e site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi4z bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(proj1(YgaD op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgaJ op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi7I input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgZ Yb4 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhs op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YO5 s a _ _ _ l ty Call Enter)).
Qed.
End QcMP.
Module QcMQ.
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
Import QjC Qez QaC QhH Qbf QaD Qjr QbYO Qlt Q9p QLn Qbak QDT QbYV QbWm Qat QT Q70 QU Qbc QbI1 QbI3 Qd8 Qan Qbj Qah QQv Qgy Qtj QtX QEZ QQ QbO QcW Qa9 Qax Qt5 Qod QYh Qac Qai QbJ QJ Qab Qaj Q9J QhD Q6h QY QajZ QaL QaQ QN QG Qay QaT Qak Qa0 QyJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem Yi7K {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Yfk s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yrg s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YSW s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSW s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YfeA entry z bs tx msg fence first O(YhI en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf3M u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhI z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YSW mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem Yi7L input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfm en bs key ->Ya en(strlit "addr")key ->Yfk en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yrg en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi7M input ctxt s0 k ex ef v lower(ev sp:word 64)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yd2 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->Ymi ex ef ev msg/\Yfk ex ef bs tx msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run Sp Bound Floor.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfE ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(YfE z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YfE u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Hit.
destruct(Ygl en bs tx target Idx(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp&Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
pose proof(eq_trans Ft1(eq_trans Ft2(Yj6 _ _ _ _ Tail2)):Yl ef=Yl z2)as Final.
split.
- split.
+destruct(YgPh input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Sponge target Kp Kb eq_refl Rm)as(_&Cell&_).
destruct(YgUL en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2&_).
exact(eq_trans(proj1(YgP z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+intros a H;rewrite(f_equal(@memory _ _)Final:memory ef=memory z2).
rewrite(Ydbd en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n Yy)with scratchStart;lia)).
exact(Y5i input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- apply(Yvk ex z2 ef bs tx msg fence first Final).
apply(YqH ex en2 z2 bs tx msg fence first).
+apply(Yvk ex z en2 bs tx msg fence first eq_refl).
apply(YqH ex en z bs tx msg fence first).
*apply(Yvk ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
*exact(Yi7L input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Rm Sponge target Kp Kb eq_refl).
+exact(Yi7K en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End QcMQ.
Module QcMR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnD Qbf Qwd QNU Qcz Q5u Qzr QT QkW Qav QiP QIs Qao QaM QfE Qwb QzK Qbo QT2 QbE Qqf QsJ QQ Qir Qac QyU QcML QcMI Q0p Qaf QJ Qab Qaj Qbl QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Section Tail.
Context(o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yi59 o x ev).
Lemma Yi7N(s t:S):Yl t=Yl s ->P s ->P t.
Proof.
intros E(V&W);split;[rewrite(f_equal(@globals _ _)E:globals t=globals s);exact V|].
exact(Y5N o s t ev W(YPv s t ev(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
Qed.
Lemma Yi7O main(s t:S):YH ev ->mapped s ->P s ->fallthrough_check sender_leaf(fun _=>false)main=true ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(YdDj main s P Yi7N sender_leaf(fun _=>false)_ ltac:(intros ? ? ? Bad;discriminate Bad)main Check s t(reached_root _ _)I Run).
intros q Pass x y R(V&J)E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(Ybl _ _ _ _ E));exact V|].
exact(Y5N o x y ev J(Yi5C ev Fe x y _ _ Store V E)).
- pose proof(YdA _(Yb2 12)q Read x y None(YJ _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Y5N o x y ev J(YPv x y ev Data D B)).
Qed.
End Tail.
Theorem Yi7P op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yi ->reached QG.entry_call start(Yh(Yax op))e -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeD op)e(Yi6w op)m ->rjbL o ev rec m ->Yi54 m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi6w op)m site x ->sender_site site=true ->Yi59 m x ev.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi6w in Tail,At.
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(YfB _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaS _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Ydi m u None(strlit "extend_memory")[Y35]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgZ Yb4 _ _ _ _ _ _(strlit "extend_memory")[Y35]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YO5 m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Ysz start en C Hit)as(amount&Arg&Small).
destruct(Yqm en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Y:Yi59 m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdDN;lia|apply YdDN;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(Yi7N m ev y u Frame(conj V Y))as Pu.
destruct(Yi6y op Op)as(_&_&Spine&_&Check).
destruct(YfM _ _ _ _ _(Q5u.binding_spine_path sender_site YgRL sender_closed _ Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YI _ _ _ _ E Mm)as Mu.
destruct(Yi7O m ev _ u t Fe Mu Pu Check Run)as(_&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Y5N m t x ev W);apply(YPv t x ev(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QT2.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMR.
Module QcMS.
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
Import QjC QaC Qbf Qlt QbYP QbWm Qat QT Q70 QU QbI2 Qan QbFD Qah Qgy QSt QQ QbO Qa9 Qt5 Qod Qb9l QY6 Qac QyU Qai QJ QY QQ6 QaL QaQ QQX QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yi7Q input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf3f en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
Lemma Yi7R input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfm en bs key ->Ya en(strlit "addr")key ->Yfk en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yrg en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(Yf3c(Yh guestFn_get_account_optional)en en z key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M At) (reached_root _ _)RM RO BsR TxR MsgR Kp Kb Ka(Yi7Q input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)as(_&ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi7S input ctxt initial k en t ret lower(ev sp:word 64)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yal bs tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Ya en(strlit "addr")key ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->Yd2 t bs pl rows n bo arr tx log builder msg fence first/\ Ymi en t ev msg/\Yfk en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(Ygl en bs tx key(proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp&Kb).
pose proof(YgPi input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Addr(proj1 RM))as(_&Cell&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(YfeH input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(YiT y);assumption|].
pose proof(QY.reached_trans _ _ _ _ _ _ Visit At)as Hit.
destruct(Ygl x bs tx key I(or_introl(conj Hi Fit)))as(Kx&Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(YfXs input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit R Kx eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)).
- apply(YqH en y _ bs tx msg fence first).
+apply(YqH en x y bs tx msg fence first).
*exact(proj2(YCY en x ev bs pl rows n bo arr tx log builder msg fence first(proj1 RM) (YPv en x ev eq_refl eq_refl eq_refl))).
*exact(Yi7R input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D Hit U P B ltac:(lia)R Sponge key Kx Bx eq_refl).
+intros owns R0;exists owns;split;[|auto].
lazymatch goal with|-YZ ?fin _ _ _ _ _ _=>apply(Yi5A y fin bs tx msg fence first owns R0 Dom Byte)end.
*intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
*intros a _;exact(f_equal(fun d=>fst d a)Data).
Qed.
End QcMS.
Module QcMT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLP Qbf Qlt QX4 Qwd QbWm Qbty Qcz Qat Qzr QT Qag Qp0 QkW Qav QIs Qcl Qan QaF Qaa Qao QfE Qgy QT2 Qtj QsJ QQ Qa9 Qac QcMS QcMP Q1D Qbe7 QyU QcMJ QcMI Q0p Q0Q Qai Qaf Qaq QJ Qab Qaj QY QN QG Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Ynd(YeD op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition Yi7T(x:S):=Yi54 x ev bs pl rows n bo arr tx log builder msg fence first/\ Ymi o x ev msg/\Yfk o x bs tx msg fence first.
Lemma Yi7U(x y:S):Yi7T x ->Yi54 y ev bs pl rows n bo arr tx log builder msg fence first ->Ymi x y ev msg ->Yfk x y bs tx msg fence first ->Yi7T y.
Proof.
intros(_&C&R)I C' R';exact(conj I(conj(YqY o x y ev msg C C')(YqH o x y bs tx msg fence first R R'))).
Qed.
Lemma Yi7V(x y:S):Yi7T x ->Yi54 y ev bs pl rows n bo arr tx log builder msg fence first ->Yi59 x y ev ->Yi7T y.
Proof.
intros J Y W;destruct(YCY x y ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(proj1 J)))W)as(C&R).
exact(Yi7U x y J Y C R).
Qed.
Lemma Yi7W(x y:S):Yi7T x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yi7T y.
Proof.
intros J E D B;apply(Yi7V x y J);[|exact(YPv x y ev E D B)].
destruct(proj1 J)as(V&I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(YiT x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma Yi7X(x y:S):Yl y=Yl x ->Yi7T x ->Yi7T y.
Proof.
intros E J;exact(Yi7W x y J(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma Yi7Y main(s t:S)allow:YH ev ->mapped s ->Yi7T s ->fallthrough_check sender_leaf allow main=true -> (forall site f args,allow f=true ->YN site f args ->YdDi main s Yi7T site f args) ->evaluate(main,s)=(None,t) ->Yi7T t.
Proof.
intros Fe M I Check Calls Run.
refine(YdDj main s Yi7T Yi7X sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(Yi7V x y J).
+exact(Yi57 ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store(proj1 J)E).
+exact(Yi5C ev Fe x y _ _ Store(proj1(proj1 J))E).
- pose proof(YdA _(Yb2 12)q Read x y None(YJ _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yi7W x y J Data D B).
Qed.
Lemma Yi7Z x y f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->YH ev ->mapped x ->Yi7T x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi7T y.
Proof.
intros K Fe M I Enter Run;apply(Yi7V x y I).
- exact(Yi58 ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M(proj1 I)Enter Run).
- exact(Yi5D ev Fe x y f args p ls rt rv K M(proj1(proj1 I))Enter Run).
Qed.
End Transit.
Theorem Yi7a input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yga e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->reached(YeD op)e(Yi6q op)z ->Yd2 z bs pl rows n bo arr tx log builder msg fence first ->scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi6q op)z(Yi6w op)m ->Yi7T z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(Yi6y op Op)as(_&Spine&_&Check&_).
destruct(YfM _ _ _ _ _(Qbty.sequence_spine_path YrV YhA1 expansion_closed _ Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi7T z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:Yi7T z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi7Y z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgZ YrV _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi6x in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(Yb2 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi7W z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi7Z z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi7Z z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YYb op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(YsY a u e x y Yb4 _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yl x=Yl z).
{ destruct Op as[->| ->].
- destruct(YgZ YrV _ _ _ _ _ _ _ _(reached_root(Yi6q 241)z)R Here)as(w&Q&H).
apply(Yi6t _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaS _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi7S input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi7U z ev bs pl rows n bo arr tx log builder msg fence first en y(Yi7X z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y7K en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy]. }
apply(Yi7W z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QT2.reached_byte_order _ _ _ _ Rm).
Qed.
End QcMT.
Module QcMU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Q9p QX4 Qwd Qbd8 QbWm Qbd5 QNU Qzr Qb1 QT Qp0 QkW QLX Qav QbZ QPm Qan QaF Qao QAE QfE QbI QaJ Qgy Q8J Qbo QS7 Qtj Qqe QOQ Qqf QsJ QQ QbO Qa9 QYh Qac QcMH QcMP Q1D QcMK Qbe7 QcMQ QRG QcMD QyU QcMR QcML QcMI Q0Q QcMT Qai Qaf Qaq QJ Qab Qaj QY QN QG QdY Qak QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi7b input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeD op)e site x ->lower<=clock x ->forallb(YaG mark allow)(functions guestAst)=true ->route_to Yi3I mark allow(YeD op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->exists z,reached(YeD op)e(Yi6q op)z/\reached(Yi6q op)z site x/\ scratch_below z rec/\Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ exists prior,reached(YeD op)e(paid_tail op)prior/\lower<=clock prior/\ Yd2 prior bs pl rows n bo arr tx log builder msg fence first/\ Ymi prior z ev msg/\Yfk prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No Gap.
destruct(YgZy Yi3I mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi6r op Op)in Edge;unfold Ydce in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaS _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi6r op Op);split;reflexivity).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(Yay _ _ _ _ Rest)as Bound.
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi7J input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _ D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as((sp&Sp&BoundSp) &Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi33 input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YO5 s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;split;[exists sp;split;[exact(Ydbs(set_locals ls(dec_clock s))y sp rv Ms Sp B)|exact BoundSp]|];split;[apply(YfE y);[reflexivity|exact Iy]|];exists s;split;[exact Price|split;[lia|split;[exact(YfE(set_locals ls(dec_clock s))s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];pose proof Fr as(FloorEv&_);destruct(Yi7M input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YO5 s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B Sp ltac:(lia)FloorEv)as(Cells&Reg);split;[exact Cells|];lazymatch goal with|-Yfk _ ?fin _ _ _ _ _=>apply(Yvk s y fin bs tx msg fence first eq_refl)end;intros owns Rt;exact(Reg owns(YhI s(set_locals ls(dec_clock s))_ _ _ _ _ _ eq_refl Rt))end.
Qed.
Lemma Yi7c input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Yad a ev ->reached(YeD op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeD op)e(paid_tail op)z/\lower<=clock z/\ Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Ymi z x ev msg/\Yfk z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7b input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgRL D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk ltac:(rewrite(Yi6r op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(YgZy YrV sender_site YgRL sender_closed _ _(proj1(Yi6y op Op))z x site(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yi7a input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi74 op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yx _)En:Yx e=Yx a)as E.
split;[exact(conj(Yey a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yed a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9I input ctxt s0 k lower a u e e ev rec Yb4 _ q av D U Saved Site Rd DRun Low Fe Gap Call(fun y b ls rt R Enter=>Yi6b input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(Yi6Q input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yi6u input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaS _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi75 op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7P op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YCY m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(YqY prior z x ev msg Cp(YqY z m x ev msg C1 C2)) (YqH prior z x bs tx msg fence first Reg(YqH z m x bs tx msg fence first R1 R2))).
Qed.
End QcMU.
Module QcMV.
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
Import Qae6 Qbf QaD QZ Qp0 QU QDS Qbc Qaa Qao Qae4 QQ Qax QxQ Qac QcMN QyU QJ Qab Qaj Qae QeC Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem Yi7d(s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp stop u last,Yn s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yn u stop/\ Y0o s u ev bs tx msg fence first/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\ evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Fresh:P u).
{ apply(YdEe s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yac;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|]]]].
split.
- assert(Old:forall q,w2n q+8<=w2n hp ->memory u q=memory s q).
{ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem). }
split.
+split.
*destruct Live as(_&_&_&_&a&b& (h&_&_&_&H&_&_&_&_&_&Msg&Fit&_) &_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
unfold Yj;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+intros owns R;exists owns;split;[|auto].
apply(YtW s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,Yac;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem Yi7e(s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\Y0o s z ev bs tx msg fence first) ->Y0o s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x/\Y0o s x ev bs tx msg fence first).
assert(Same:forall x y:St,Yl y=Yl x ->Q x ->Q y).
{ intros x y E(Px&W);split;[|exact(YIy s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(YoT x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx(Px&W)Check E. pose proof(YdA _(Yb2 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YoT x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_&_&_&_&a&b&R&_).
exact(YIy s x y ev bs tx msg fence first W(YCY x y ev bs pl rows n bo arr tx log builder msg fence first R(YPv x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdEi,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao7 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdEj,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb2 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
destruct(Same z mid eq_refl Pz)as(Pmid&Wmid).
assert(Py:Q y).
{ split;[exact(YoT mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_&_&_&_&a&b0&R&_).
exact(YIy s mid y ev bs tx msg fence first Wmid(YCY mid y ev bs pl rows n bo arr tx log builder msg fence first R(YPv mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YTG YdEk,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTG,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YTG gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YTG gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(Yi7d after fin(strlit "da")YdEm YdEl ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root(proj1 Pa)Decision)as(hp&stop&u&out&_&_&_&_&Wu&Pu&R&RunQ&Eq).
apply(Same out fin Eq);exact(Read YdEl u out _(path_mapped _ _ _ _ Ma R) (conj Pu(YIy s after u ev bs tx msg fence first(proj2 Pa)Wu)) (proj2(proj2 delegation_readers))RunQ).
Qed.
End QcMV.
Module QcMW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Qbd9 Qwd Qbd8 QbWm Qbd5 Qbd7 QNU Qzr Qb1 QT Qp0 QU QkW Q0t QDS Qbc QLX Qav QbZ Qan QaF Qaa Qao QAE QfE QbI QaJ Qgy Qbo Qqe QOQ QcLE QsJ QEZ QQ QbO Qa9 Qac QcMU QcMP Q1D QcLt QcMQ QcMN QcMV Qai Q3T Q8v QbFf Qaq QJ Qab Qaj QY QN QG QCE Qak QLi QhX Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi7f op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yga mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd2 mid bs pl rows n bo arr tx log builder msg fence first ->YdEt mid ev val ->YdcR mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->Y0o mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya4 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaS _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YU1,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yga5 _ _ _ _(proj1(proj2(YgaD op Op)))Mu R Mark)as(-> & ->).
apply(YIy mid g u ev bs tx msg fence first(pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(Yi7A g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (YoT mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YWZ mid g _ _ eq_refl Placed)Dl(Project 1)Gate).
Qed.
Lemma Yi7g input ctxt s0 k lower(en y:S)ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yjn en ->lower<=clock y ->mapped en ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P en ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")orig ->Yec en bs tx orig ->evaluate(Yjn,en)=(Some(panSem.Return rv),y) -> (forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->Y0o en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(Yi7e en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs&_&Found&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in*.
assert(Path:reached Yjn en(Yh guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold Yjn;econstructor;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(Yi50 en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt&target&Addr&Loc).
destruct(Yi7G en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp&Sp&Bound).
exact(YIy en v z ev bs tx msg fence first(pass_frame en v ev bs tx msg fence first eq_refl) (Yi7M input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Root Path)U Saved ltac:(lia)Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma Yi7h input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhs op)(ev+n2w 240)%w ->Ysf(YeD op)z P ->reached(YeD op)z(YgaC op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhs op)]Yjn ls rt ->reached QG.entry_call start Yjn(set_locals ls(dec_clock s))) ->reached(YgaC op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->Y0o s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya4 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgaC,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiT s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yga5 _ _ _ _(proj1(Yga6 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_&Bad);discriminate Bad.
- match goal with R:evaluate(Yjn,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YoT x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdEu en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdEn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3F input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;pose proof(Yi7g input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved(Real _ _ Enter)ltac:(lia)Ms Fr Gap Floor Order(Same s en eq_refl Live)Ien Aen(or_introl Range)Call Inner)as Pass;refine(YIy s en x ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl) (YIy en y x ev bs tx msg fence first Pass(YIy y mid x ev bs tx msg fence first(pass_frame y mid ev bs tx msg fence first eq_refl)_)));refine(Yi7f op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site[Var Local(strlit "code_address")]Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiT y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YWZ y mid ev rv eq_refl Placed)(YdcS y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi7i input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Yad a ev ->reached(YeD op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeD op)e(YgaC op)z/\lower<=clock z/\ Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Ymi z x ev msg/\Yfk z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(Yi7c input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi6r op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi6r op Op);reflexivity).
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(proj1(YgaD op Op))e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(YgaJ op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(Yay _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YIy s mid x ev bs tx msg fence first _ Pass).
refine(Yi7h input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _ D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgZ Yb4 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhs op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(reached_trans _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YO5 s q _ _ _ l ty H Enter))).
Qed.
End QcMW.
Module Q1E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgP Qbd9 Qwd Qbd6 QNU QbS8 Qb1 QT Qp0 QU QLX Qav QbZ QaF Qao QAE QaG QfE QbI Qgy Qbo Qqe QQ QRJ Qe8 QbS7 QcMN QcMO QyU QcMW Qai QbFf Qos Qaq QJ Qab Qaj QY QN QG Qe0 QCE Qak QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi7j(s t:S)key f args ev cost:YsD f=Some cost ->mapped s ->YH ev ->YE s ev ->Yyp s t key f args ->Yi59 s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Frame:globals z=globals s/\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold YsD in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YDF en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;exact(Yi5B ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxb en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
  Lemma Yi7k ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:S)q bound,nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->Yle s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Yle z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ Y0o s z ev bs tx msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya4 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YsD _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaS m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:Yyp s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(Yg9S s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;pose proof(Y1L s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;pose proof(proj1 Ps)as(_&_&Stack&_);pose proof(YdDr key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdDq key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&PassZ&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];split;[|cbn[scanned_to];rewrite Price;exact Kz];exact(YIy s(set_var k val(set_locals(locals s)z0))z ev bs tx msg fence first(YCY s _ ev bs pl rows n0 bo arr tx log builder msg fence first(proj1(proj1(proj2 Ps))) (Yi7j s _ k f args ev cost Price M Fe(proj1 Stack)Bind))PassZ)end end.
Qed.
End PriceReach.
Theorem Yi7l op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->let J:=fun u=>Yle u ev rec ev bs pl rows n bo arr tx log builder msg fence first in J e ->reached(YeD op)e goal x ->price_site goal=true ->Y0o e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgR9 op Op)as(Cut&_&Sc&_).
destruct(YgaI op Op)as(Scan&Check).
destruct(Yi7k price_site outside_price(Yhs op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&PassZ&Kz).
apply(YIy e z x ev bs tx msg fence first PassZ).
exact(Yi7F op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz(Kz Sc)Rs Mk).
Qed.
Lemma Yi7m input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Yad a ev ->reached(YeD op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ Y0o a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(Yi7i input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YIy a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YIy e mid x ev bs tx msg fence first(Yi7l op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End Q1E.
Module Qq3.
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
Import QbSC Qg8 Qg1 QaJ Qai QJ QN QG Qmo QT Qab QbS9 Qoy QS7 QaF Qah QQ Qac QsC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSl Qhr QaL Qb1 QhX QaI Qbr QaR Qa5 FrameIterationWork QcM QaA Qap QbU QCO Qcn BBCopy Qam QjO QbZ Qao.
Import ListNotations.
Import QlX QbSE Qcs.
Import QbSA BBCall Qzr Qsw QWy QRG.
Import Qsm QcMD QcMF QNU QcMH QaG QT5 QVb QdU QgS Q1E QcMN.
Import Qji.
  Definition Yi7n(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->Yme(dec_clock x).
Lemma Yi7o start lower:Yi7n start lower ->Yi6R start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op bs pl rows n bo arr tx log builder msg fence first(ev&rec&r&t&Fr&Lo&Gap&Stack&RM&Rows&Links).
exact(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first RM(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.
  Lemma Yi7p(s:state 64 HostMemory.HostMemory)ev rec msg bs pl rows n bo arr tx log builder other fence first:YmJ bs pl rows n bo arr tx log builder other fence first s ->YaB s ev rec ->Ybi s ev msg ->YbW s msg 152/\YbW s msg 160.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&_& (hp&Rows) &_)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YE in E,E2;rewrite E2 in E;injection E as<-.
exact(Yy9 s hp ev a b msg Rows L).
Qed.
Definition Yi7q(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yam a bs pl rows n bo arr tx log builder msg fence first/\ Ybi a ev msg/\YcD bs tx msg fence first x ev.
Import Qsw.
Theorem Yi7r input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi7n start lower ->Ym4 start lower ->Yi7q start lower ->Yi6K start lower(fun v=>v=242) (fun a z _=>Yg9V a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match Yg9n start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YSY input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9I input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3W input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIy x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLY 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6Q input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem Yi7s input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi7n start lower ->Ym4 start lower ->Yi7q start lower ->Yg9Y start lower ->Yg9U start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,Yg9V a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg52 start x y u pc Bx Run Ey P2).
exact(Yi7r input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.
Theorem Yi7t input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi7n start lower ->Ym4 start lower ->Yi7q start lower ->Yi6K start lower(fun v=>v=241) (fun a z _=>Yg9Z a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match Yg9o start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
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
exact(Yi6Q input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem selected_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi7n start lower ->Ym4 start lower ->Yi7q start lower ->Yg9c start lower ->Yg9Y start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,Yg9Z a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg52 start x y u pc Bx Run Ey P2).
exact(Yi7t input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End Qq3.
Module QcMX.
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
Import ffi.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import ListNotations.
Import QT Qao Qcd Qbp Q4F QjG QJ QN QbS6.
Open Scope N_scope.
Definition creation_setup f:=Ydx Yic f||bool_decide(f=strlit "get_account").
Definition Yi7u(q:prog 64):=match q with|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f&&negb(bool_decide(f=strlit "extend_memory")) &&negb(bool_decide(f=strlit "get_account")) |_=>false end.
Definition Yi7v:=Eval vm_compute in grow_bad Yi7u[]20.
Definition creation_prefix(double:bool):=before_mark Yjy(Yh(if double then guestFn_op_create2 else guestFn_op_create)).
Local Opaque Yi guestAst evaluate Yi7v.
End QcMX.
Module Qri.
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
Import Qg1 QJ QN Qmo Qaq QT Qab Qqf QbD.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaI Qbr QaR Qa5 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import BBCall.
Import QdU Q1E.
  Import QcMX QkL QbFA QbFC Qkt Qtp.
Definition YfF(d:bool):=Yh(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers(d:bool) {F}(e:state 64 F)ev rec:= (d=false ->forall site args,YN site(strlit "get_account")args ->YcQ(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\ (forall site f args,(if d then YfXl f else YfXb f)=true ->f<>strlit "alloc" ->YN site f args ->YcQ(creation_prefix d)e(rjbL e ev rec)site f args) /\ (forall en,reached(YfF d)e YbT en ->YfxK e ev rec en) /\ (forall u2 last2 exn,reached(YfF d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qri.
Module QcMY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ QRU Q5u QkL Qav Qcd Qbp QcB Qbd Qaq QJ Qab QN Qri QbS6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition Yi7w(q:prog 64):=match q with|Seq(If _(Raise _ _)panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data") |_=>false end.
Definition Yi7x f:=bool_decide(f=strlit "generic_create").
Definition Yi7y(q:prog 64):=match q with|DecCall _ _ f _ _|panLang.Call _ f _=>Yi7x f|_=>false end.
Definition Yi7z:=Eval vm_compute in grow_bad Yi7y[]20.
Definition Yi80 f:=negb(Ydx Yi7z f).
Example generic_origin_tables:forallb(Yrh Yi7w Yi7x)(functions guestAst)=true/\ forallb(YaG(Yij Yi7w(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaG Yi7y Yi80)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example generic_op_shape d:excludes_site(Yij Yi7w(fun _=>false))(fun _=>true)(YfF d)=true/\ Yi7w(YfF d)=false/\ checked_binding_spine Yi7y Yi80(YfF d)=true/\ before_mark Yi7y(YfF d)=QBJ.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.
Lemma YZv d(e en:S):code e=Yi ->reached(YfF d)e YbT en ->exists pre,evaluate(QBJ.creation_prefix d,e)=(None,pre) /\Yl en=Yl pre.
Proof.
intros C R.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Ygd Yi7w(fun _=>false)Yi7x D Par(YfF d)e en YbT C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi7y q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi7y Yi80 Closed _ Spine e x q C At Mark)as Path.
destruct(YAr _ _ _ _ _ Path)as(pre&Run&Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End QcMY.
Module QcMZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ QRU Q5u QkL QcB Qbd Qaq QJ Qab QN Qri.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import QcMY QZZ Q4F QaN Qb1L Qbct Qbcu Qbcs QU Qae Qad Qac QQ.
Import ListNotations.
Lemma Yi81 target(u:S)p s:caller_path Yi7y target u p s ->Yjy target=true ->caller_path Yjy target u p s.
Proof.
intros P On.
assert(Off:forall q,Yi7y q=false ->Yjy q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply after_seq;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.
Lemma Yi82 d(e en:S):mapped e ->reached(YfF d)e YbT en ->exists u prior ca,caller_path Yjy(YDi d)u(creation_body d)e/\ evaluate(creation_cut true d,e)=(None,prior) /\Yn prior ca/\ (w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yac ca(n2w 24))) /\ Ya en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Ygd Yi7w(fun _=>false)Yi7x D Par(YfF d)e en YbT C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi7y q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi7y Yi80 Closed _ Spine e x q C At Mark)as Path.
assert(First:first_mark Yi7y(YfF d)=Some(YDi d))by(destruct d;vm_compute;reflexivity).
pose proof(Yeea _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as<-.
destruct Here as[Ef Ea];subst f args.
pose proof(Yi81 _ _ _ _ Path eq_refl)as P.
destruct(YgZe e x d M P)as(y&z&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(YAr _ _ _ _ _ To)as(prior&E&Frame).
rewrite YgZf in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold Yn;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(YgZb x d ls rt ca(proj1(path_mapped _ _ _ _ M At))LocalKey Enter).
Qed.
End QcMZ.
Module QcMa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ QZZ QbdN QbdP Qbcs Qlf QvH Qan Qcm QaN QlE Qey QQ Qbd QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc2 Yc1 YG).
Import alignment.
Import QJ QcMZ QcMY QgW QU QaL QkL Qri Qb3 Qab.
Theorem Yi83(h en:S)second bs pl rows n bo arr tx log builder msg fence first:mapped h ->Scratch h ->reached(YfF second)h YbT en ->w2n YG<=w2n bs -> (forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->Yam prior bs pl rows n bo arr tx log builder msg fence first) ->exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(Yi82 second h en M At)as(u&prior&ca&Path&Cut&Hp&Room&Arg).
destruct(YZv second h en(proj1 M)At)as(pre&Exec&Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp&old&fresh&warm&L).
pose proof(Yde prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
specialize(Room Limit).
destruct(Ygb6 h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_).
pose proof(Yde pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YJf prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)) (YtT prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(YrP prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yac ca(n2w 24))old fresh warm L New(Yl7 ca _)ltac:(lia) (eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
destruct(YgbB prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yac ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)as(Bot&Region).
exists ca;split;[exact Arg|].
exact(Ycf pre en bs tx msg fence first ca(Ya3 pre en _ _ _ _ _ Entry) (conj Al(conj Bot Region))).
Qed.
End QcMa.
Module QcMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY8 Qbc7 QbcA Qbc6 Q5u Q6U QkL Qb3d Qaa Qao Qbp QaN Qbd QyU Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Local Abbreviation cut_body:=(before_mark gc_m1 YbT).
Example Yi84:checked_binding_spine account_mark YgXT cut_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi85(en x:S)site args:code en=Yi ->reached cut_body en site x ->YN site(strlit "get_account")args ->caller_path account_mark sender_site x YbT en/\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgXT YOW _ Yi84 en x site C At Mark)as Path.
change(caller_path account_mark site x(before_mark gc_m1 YbT)en)in Path.
rewrite YgXe in Path|-*.
cbn[before_mark gc_m1 YfXd sender_read size_guard]in Path.
destruct(Qb3d.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfPk _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfPk _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3d.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfPk _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfPk _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
assert(Ends:forall q z,caller_path account_mark site x q z ->account_mark q=true ->site=q/\x=z).
{ intros q z H On;inversion H;subst;try congruence;split;reflexivity. }
destruct(Ends _ _ Last eq_refl)as(-> & ->).
split.
- eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
- exact(eq_sym(proj2 Here)).
Qed.
Lemma Yi86(s t:S)ev:YH ev ->YJE s t ev ->Yi59 s t ev.
Proof.
intros(Lo&Hi&_) (G&D&B&W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMb.
Module QcMc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcB QY8 Qbc7 QbcA Qbc6 QbeB Qku Q6U QkL Qav Qb3d Qcd QaN QQ Qbd Qac QJ Qab QN QbS6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Definition Yi87(p:prog 64):bool:=match p with Seq(panLang.Call _ f[Var Local k])_=>bool_decide(f=strlit "warm_address") &&bool_decide(k=strlit "contract_address") |_=>false end.
Definition Yi88:=Eval vm_compute in grow_bad Yi87[]20.
Definition Yi89 f:=negb(Ydx Yi88 f).
Example warming_closed:forallb(YaG Yi87 Yi89)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine Yi87 Yi89 YbT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8A(s w:S)k sh f args b:caller_path Yi87 Yhq w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path Yi87 Yhq w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.
Lemma warming_origin(en w:S):mapped en ->reached YbT en Yhq w ->exists x p ls rt rv z,caller_path account_mark sender_site x YbT en/\ QJ.entry_call x(strlit "get_account")sender_args p ls rt/\ evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\Yl w=Yl z/\ FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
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
assert(AtX:caller_path account_mark sender_site x YbT en).
{ rewrite YgXe;unfold x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
}
rewrite sender_binding in Last.
destruct(Yi8A _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite YgXi in Next.
destruct(Yi8A _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Tail).
assert(Cx:code x=Yi)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=Yi).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Code&_).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
pose proof(YgXj post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3d.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgXm _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcMc.
Module QcMd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw QY8 QbgH QdU Qb3 Qku QZ QT QkL QcM2 QcMb QcMc Q74 Qan QaF Qaa QbL Qao QaG Qgy Qtj QQ QbO Qa9 Qac QyU QVb QT5 Q0p Qai QJ Qab QY QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QSf Qlf QbeB QcM0 QgW QcLm Qla.
Definition warm_sender(h:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,YH ev/\YE h ev/\empty_word h/\ Yd2 h bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yal bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yj h ev 168=Yj h msg 152.
Definition Y73(h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YE h ev/\empty_word h/\ Yd2 h bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yal bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yj h ev 168=Yj h msg 152.
Definition Yi8B(s:S)ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yj s ev 168=Yj s msg 152/\Ykv s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd2 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.
Theorem Yi8C input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->Y73 h ev bs tx msg fence first ->reached YbT h Yhq w ->Yi4e w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Yi8B w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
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
exists pl,rows,n,bo,arr,log,builder.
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
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymg bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya3 z w _ _ _ _ _ Frame X(Move X R)). }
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
Theorem Yi8D input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->Y73 h ev bs tx msg fence first ->reached YbT h Yhq w ->Yi4e w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Yi4h w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(Yi8C input ctxt s0 k lower a u h w ev bs tx msg fence first D U P Site Rd Run Low M Sender Reach)as(Row&Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl&rows&n&bo&arr&log&builder&Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End QcMd.
Module QcMe.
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
Import Qbf QgP Qbcr QBJ QOi QBu QT Qqn QcM5 QbFA QkW Qan Qcq Qaa Qao Qcd Qcm Q4F QsP Qqf QAF QQ QjG QfH Qbd Qfd Qac Qaq QJ QbD Qaj Qbv QlN QN QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi8E(start e:S)ev rec(second:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e Yc2 Yc1 YG -> (second=false ->forall site args,YN site(strlit "get_account")args ->YcQ(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->Yea(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(Yi61 e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
enough(Scan:forall n q,Yjs(pair_store second n)(effect_function(YgZV second)5)q=true ->Yea(creation_prefix second)e Q q)by exact(Scan _ _(YgZW second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(YBq(creation_prefix second)e Q T _(YpQ _ _ Q T(YgZV second)_ M 5)M(pair_store second n)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YgZV in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGx start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfXa in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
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
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- intros q Sp.
destruct(Ynx q)eqn:L.
+intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(Yfwk x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+destruct(YgZX _ _ _ Sp L)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End QcMe.
Module QcMf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw QY8 QbgH QdU QT QkL QcLR QcMb QbL Qao Qbp QaG Qgy QQ Qac QyU QVb QT5 Q0p Q2Z QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition Yi8F(h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,YH ev/\YE h ev/\empty_word h/\ Yd2 h bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first h ev.
Lemma sender_runtime(h:S):mapped h ->Yi8F h ->YU3(before_mark gc_m1 YbT)h(strlit "get_account")Y8p.
Proof.
intros M(ev&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Fr&Ev&Emp&Idx&Target)site args x p ls rt Here Route Enter.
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
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Ix))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YS9 x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcMf.
Module QcMg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QT QcLz QkL QcM9 QU QgW Qbcs QcMa QkG QcMd QZ Qab QcMY QcMe QcM3 QcMf QcM8 Qan QaF Qao Qcm Q4F Qqf QQ Qa9 QT5 Qai QJ QbD Qaj QY QN QG Qri QcM0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi8G input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yea(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfF d)e YbT en ->Yi8F en/\ (Yj e ev 168=Yj e msg 152 ->Y73 en ev bs tx msg fence first) /\ Yi5X e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8E start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi3W input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5W start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YZv d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6C e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6D input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi5t ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y6F pre en msg Frame(Links H))|]. refine(Yi83 e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcMg.
Module QcMh.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN QbE Qav QN QT QWH Qbo.
Import words.
Import QbS6 Qcd QY.
Local Opaque evaluate Yi guestAst.
Import QkL.
Section Cut.
Variables(stop target:prog 64->bool) (allowed:funname->bool).
  Fixpoint enclosing_cut(p:prog 64):option(prog 64):=if stop p then Some p else if target p then None else match p with|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None|Dec _ _ _ b=>enclosing_cut b|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None|_=>None end.
Hypothesis closed:forallb(YaG target allowed)(functions guestAst)=true.
Lemma Yi8H {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->target goal=true ->exists u,reached p s cut u/\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all:try solve[injection Q as<-;exists st;exact(conj(reached_root _ _)Reach)].
all:destruct(target _)eqn:No in Q;try discriminate Q.
all:destruct(Ya4 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|];pose proof(YfB _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+pose proof(YaS target allowed closed _ _ _ _ Cu L Tail);congruence.
+destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(YaS target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.
Import string.
Import ListNotations.
Definition Yi8I(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce") |Dec k One _ _=>bool_decide(k=strlit "reservoir") |_=>false end.
Definition Yi8J:=Eval vm_compute in grow_bad Yi8I[]20.
Definition Yi8K f:=negb(Ydx Yi8J f).
Example nonce_safe_closed:forallb(YaG Yi8I Yi8K)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 Yi8I Yi8K YbT=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8L {F}(en u:state 64 F)branch:code en=Yi ->reached YbT en branch u -> (branch=gc_col \/branch=Yc4) ->exists v,reached YbT en gc_t2 v/\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(Yi8H gc_m2 Yi8I Yi8K nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.
Import QAB QbG Qaf.
Local Definition Yi8M(p:prog 64):=match p with|Seq a b=>excludes_site Yi8I Yi8K a&&excludes_site Yi8I Yi8K b|Dec _ _ _ b=>excludes_site Yi8I Yi8K b|panLang.Skip=>true|_=>false end.
Local Lemma Yi8N {F}(s t:state 64 F)p q:Yi8M p=true ->code s=Yi ->reached p s q t ->Yi8I q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(Ya4 _ _ _ _ At)as[[_ E]|(a&u&Edge&Within)];[symmetry;exact E|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[Yi8M]in Check;inversion Edge;subst;try apply andb_true_iff in Check as[H1 H2];exfalso;match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _|- _=>pose proof(YaS Yi8I Yi8K nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.
Local Lemma Yi8O {F} g a b(s y:state 64 F)p:child_run(If g a b)s p y ->y=s/\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with|- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma Yi8P(en u:state 64 HostMemory.HostMemory)branch:code en=Yi ->reached YbT en branch u -> (branch=gc_col \/branch=Yc4) ->reached YbT en gc_t2 u.
Proof.
intros C At Arms.
destruct(Yi8L en u branch C At Arms)as(v&R&Tail).
assert(Mark:Yi8I branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(YJ _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(Ya4 _ _ _ _ Tail)as[[_ Eq]|(q&x&Edge&Within)];[symmetry;exact Eq|].
pose proof(YfB _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- destruct(Ya4 _ _ _ _ Within)as[[_ Eq]|(p&y&Choose&More)];[symmetry;exact Eq|].
destruct(Yi8O _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+exact(Yi8N _ _ gc_col _ eq_refl Cv More Mark).
+exact(Yi8N _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(YgfQ v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exact(Yi8N _ _ Yc4 _ eq_refl Cv Within Mark).
Qed.
Import QcMc QbeB.
Definition Yi8Q:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Yi8R f:=negb(Ydx Yi8Q f).
Example collision_safe_closed:forallb(YaG gc_m2 Yi8R)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut Yi87 gc_m2 Yi8R YbT=Some Yhq.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 Yi8R Yhq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi8S(en u:state 64 HostMemory.HostMemory)branch:code en=Yi ->reached YbT en branch u -> (branch=gc_col \/branch=Yc4) ->exists w,reached YbT en Yhq w/\caller_path gc_m2 gc_t2 u Yhq w.
Proof.
intros C At Arms.
pose proof(Yi8P en u branch C At Arms)as Hit.
destruct(Yi8H Yi87 gc_m2 Yi8R collision_safe_closed _ _ before_collision en u gc_t2 C Hit eq_refl)as(w&Enter&Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 Yi8R collision_safe_closed _ collision_spine w u gc_t2(YJ _ _ C _ _ Enter)Path eq_refl)).
Qed.
End QcMh.
Module QcMi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ Q5u QkL Qav Qbd QJ Qab QN Qri.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import QcMY QcMh QZZ QGa Q4F Qak Qaf QbE Qbo.
Example handler_nonce_cut d:enclosing_cut Yi7y Yi8I Yi8K(YfF d)=Some(YDi d).
Proof. destruct d;vm_compute;reflexivity. Qed.
Example after_start_clear:excludes_site Yi8I Yi8K QGa.after_started=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8T d(e t:S):code e=Yi ->reached(YfF d)e Yc4 t ->exists en,reached(YfF d)e YbT en/\reached YbT en Yc4 t.
Proof.
intros C At.
destruct(Yi8H Yi7y Yi8I Yi8K nonce_safe_closed _ _(handler_nonce_cut d)e t Yc4 C At eq_refl)as(x&Enter&Path).
pose proof(YJ _ _ C _ _ Enter)as Cx.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(b&y&Edge&Within)];[discriminate Bad|].
pose proof(YfB _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold YDi in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx YfXZ Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(YaS Yi8I Yi8K nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
Qed.
End QcMi.
Module QcMj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTd QdU Qb3 QvH Qao Qgy Qakm QlE Qey QyU Q0p Qab QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qbck.
Lemma Yi8U(x z:S)bs pl rows n bo arr tx log builder msg fence first hp stop rec:window_output x z hp stop bs rec ->Yd2 x bs pl rows n bo arr tx log builder msg fence first ->Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Ycc x z bs tx msg fence first.
Proof.
intros Out(RM&Cache&Idx).
destruct RM as(h&old&fresh&warm&L).
pose proof(Yde x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell) (YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(unfold YgZA;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts")ltac:(unfold YgZA;cbn[List.map List.In];tauto))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YrP x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(Yde9 x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(Y1t x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End QcMj.
Module QcMk.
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
Import Qbcj Qbck QT Qan Qah QQ Qac Qai QJ QN QG Qb3p Qae.
Import Qbcl QcLf Qbcp Qbca Qb9o QqV QY Qab Qao QU QbO QgS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Import QcMj Qgy Qbcg Qbcd Qb3 QdU QaQ QaC Qtj QnN QaG Qlt QyU.
Import Qb9m Qbck QZ Qaa Qar.
Theorem Yi8V input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YE s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yj t msg 32=Yj s msg 32/\ YE t ev/\Yd2 t bs pl rows n bo arr tx log builder msg fence first/\ Yfk s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(f_equal(fun z=>Yj z msg 32)Eq)|].
split;[unfold YE;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(YfE s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(Ya3 s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoG s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgZ2 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4Q input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxK ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxK;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgZJ input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi8U a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(YfE y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
{ assert(E:Yj y msg 32=Yj x msg 32).
{ unfold Yj;refine(Yf3e x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark fence(w2n first-w2n fence)_(or_intror(conj eq_refl eq_refl))_).
unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Yj in*;rewrite(f_equal memory Et:memory t=memory b), (window_low _ _ _ _ _ _ Out(msg+n2w 32)%w), (f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold YE;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _(or_introl eq_refl)),Ka by(unfold YxK;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(YfE b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiM x bs tx msg fence first O X R(Ya3 s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:YZ y bs tx msg fence first Both).
{ refine(proj1(YgYy x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(Ya3 b t _ _ _ _ _ Et Both(Pass Both(Ya3 y a _ _ _ _ _ Ea Both Y))).
Qed.
End QcMk.
Module QcMl.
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
Import QT QU Qao QSf Qah QQ QbO Qac Qai Qaf QJ Qab QnN QY QN QG QaT.
Import SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLR QcLg QcLh Qbca Qfn QbO QY QnN Qan QU.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMk QcM2 Qgy QgW QdU QbaH Qlt Qb3 QSf QaG Qtj Qa9.
Import QZ.
Theorem Yi8W input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YE en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Yj z msg 32=Yj en msg 32/\ YE z ev/\Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Yfk en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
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
pose proof(Ycf en e bs tx msg fence first target(Ya3 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi5r input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Ycf e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWf mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YE x ev).
{ change(YE mid ev);unfold YE;rewrite(YtR e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YMm e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yi8V input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoG mid x _ _ _ _ eq_refl Bk)Ixx)as(MsgKeep&ActL&IL&Move).
split.
{ unfold Yj;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold YE;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(YfE last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(Ya3 en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(Ya3 mid x _ _ _ _ _ eq_refl X Rm))as(Y&Ry&Keep).
exists Y;exact(conj(Ya3 last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.
Theorem Yi8X input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YE en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->YE z ev/\Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Yfk en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(Yi8W input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End QcMl.
Module QcMm.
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
Import QbcE QVL QT QcLu QkL QcLi QcLR QcLv QcLm Q74 Qbp QQ QbO Qkz QJ QjZ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QAB QY8 QHE QJb QaG Qyq Qaq QeN Qab.
Definition nonce_part(hit:bool):=if hit then gc_col else before_mark Ytf Yc4.
  Lemma Yi8Y(s x:S)ev hit q args:mapped s ->YE s ev ->lreach(nonce_part hit)s q x ->YN q(strlit "increment_nonce")args ->gas_step s x ev/\Y1j s x/\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq Y1H tail)u q x ->hasc(strlit "increment_nonce")tail=false ->u=x/\args=sender_args).
{ intros tail u Path Clear.
destruct(Yew _ _ _ _ _ Path)as[[->_]|[N|(z&_&Z)]].
- contradiction.
- destruct(YFo _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(Ygf _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq Y1H(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark Ytf(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq Y1H tail)))s q x)in R.
destruct(YmB _ _ _ _ _ _ _ R)as[[->_]|(v&_&_&Path)];[contradiction|].
destruct(Yew _ _ _ _ _ Path)as[[->_]|[N|(u&Write&Z)]].
+contradiction.
+exfalso;exact(Ygf _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:YgYX ev store)by(apply YgYa;vm_compute;reflexivity).
destruct(G(set_var(strlit "reservoir")v s)x None M A(or_introl eq_refl)Write)as(Step&Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End QcMm.
Module QcMn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw QY8 QbgH QdU QT QcM2 QcMb QcMc Q74 Qaa Qao QaG Qgy Qtj QQ QbO Qac QyU QVb QT5 Q0p QJ Qab QN Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU Qlf QbeB QgW QcLm.
Import QcMm SiteTracker QHE QJb QcLS QcLR.
Definition Yi8Z(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YE s ev/\ Yd2 s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")addr/\Ycv bs tx msg fence first s addr.
Lemma nonce_read(s:S)hit:mapped s ->Yi8Z s ->YU3(nonce_part hit)s(strlit "increment_nonce")Yi3q ->YU3(nonce_part hit)s(strlit "increment_nonce")Yi3r.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0)Edits site args x p ls rt Here Route Enter.
destruct(Yi8Y s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:Yi59 s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first s x(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(Ymg bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Read))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read)) (conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End QcMn.
Module QcMo.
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
Import Qbw QHE QVL QgW QJb Qb3 QT QU QcLm Qaa QaG Qtj QQ QyU Q0p Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcMl QcMn QdU Qa9 Qan Qgy Qao.
Definition Yi8a(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\Yd2 s bs pl rows n bo arr tx log builder msg fence first/\ Yci s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yal bs tx/\YH ev/\YE s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.
Lemma Yi8b input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi8a s ->QJ.entry_call s(strlit "account_deployable")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi8Z(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya3 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8X input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Ycf s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymg bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya3 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi8c(s t:S)ev:Yi8a s ->YE s ev ->gas_step s t ev ->Y1j s t ->Yi8a t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key)Act(G&D&B&W)Names.
unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi59 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YTI s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+unfold YE;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymg bs tx msg fence first s t sender Pass Key).
Qed.
End QcMo.
Module QcMp.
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
Import QcLP Qbw QHE QVL QgW QJb Qb3 QT QU QcLe QcLm QaG Qtj QQ QyU Q0p Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcMo QdU Qao.
Lemma Yi8d input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi8a s ->QJ.entry_call s(strlit "is_account_alive")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi8a(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4P input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Ycf en z bs tx msg fence first ca Pass(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Ycf z q bs tx msg fence first ca(Ya3 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YE z ev);unfold YE.
rewrite(Y7K en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymg bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya3 z q _ _ _ _ _ eq_refl X(Pass X(Ya3 s en _ _ _ _ _ eq_refl X R))).
Qed.
End QcMp.
Module QcMq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHE QVL QJb QcLm QaG QQ Qbd Qkz QjZ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import QbcE QcMh QkL QJ QY Q6U Qb3d QaN.
Definition Yi8e ev(p:prog 64):=forall(s u:S),mapped s ->YE s ev ->caller_path gc_m2 gc_t2 u p s ->exists x,reached p s YG7 x/\gas_step s x ev/\Y1j s x/\ caller_path gc_m2 gc_t2 u YG7 x.
Lemma nonce_decl ev k sh e q:~YgYU k ->Yi8e ev q ->Yi8e ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(YfPk _ _ _ _ _ _ _ _ Route eq_refl)as(v&E&Shape&Rest).
destruct(Q(set_var k v s)u M Act Rest)as(x&At&G&L&A).
exists x;split.
- eapply reached_trans;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi8f ev p q:YgYX ev p ->gc_m2(Seq p q)=false ->Yi8e ev q ->Yi8e ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qb3d.path_seq _ _ _ _ _ _ Route Off)as(z&Run&Rest).
destruct(Gas s z None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Az:YE z ev)by(unfold YE;rewrite(proj1 G);exact Act).
destruct(Q z u(YI _ _ _ _ Run M)Az Rest)as(x&At&H&L&A).
exists x;split.
- exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(YgYW _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.
Theorem Yi8g ev:Yi8e ev YUQ.
Proof.
apply nonce_decl;[unfold YgYU;intros[H|H];discriminate H|].
apply Yi8f.
- apply gas_if,YgYb;[apply YgYZ;unfold YgYU;intros[H|H];discriminate H|apply YgYY].
- reflexivity.
- apply nonce_decl;[unfold YgYU;intros[H|H];discriminate H|].
apply nonce_decl;[unfold YgYU;intros[H|H];discriminate H|].
apply Yi8f;[apply YgYa;vm_compute;reflexivity|reflexivity|].
change(Yi8e ev YG7).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold Y1j;intros;reflexivity|exact R].
Qed.
Import QcMp QcMn QcMo QaF QG QbO Qai Qac.
Lemma Ye3X(s w:S)k sh f args b:caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\shape_of v=rt/\ caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.
Theorem Yi8h input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbT en Yhq w ->evaluate(Yuy,w)=(None,s) ->Yi8a s) ->Yi8Z t.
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
pose proof(Yi8d input ctxt s0 k lower s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi8g ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi8c q x ev Post Active Gas Names)as X.
unfold YG7 in PathX,Reach.
destruct(Ye3X _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&_&_&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(Yi8b input ctxt s0 k lower x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)).
Qed.
End QcMq.
Module QcMr.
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
Import QVL QgW QT QU QcLR QcLl Q74 Qcq Qao QaG QsJ QQ Qbn Qkz QJ Qab Qbv QjZ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QdU QcLm QcMo QFv.
Lemma Yi8i(s t:S)ev:mapped s ->Yi4h s ev ->evaluate(Yuy,s)=(None,t) ->Yi8a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read)Run.
destruct(Y9u s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi4c s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(Ymg bs tx msg fence first s t sender Move Read))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YE;rewrite(f_equal globals Exit:globals t=globals fin), (YYd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YYd en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcMr.
Module QcMs.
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
Import SourceSemantics Parameters.
Import QBJ Qcz QrA QjN QT QU QbFC QkL QWZ Qyq QbZ Qao QbI QGa QSL Q4F Qkt Qtp Qqf QaN QQ Qbd Qac QJ QbD Qab QY QN QG QTF Qas Q7s.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi8j {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yea(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) -> (forall en,reached(Yh guestFn_op_create)e YbT en ->Yhxl e ev rec en) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yg9 _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfXh u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yp9 e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhxn en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhE e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOh post w' e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QGa.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhE e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfxA u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGa.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi8k {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yea(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) -> (forall en,reached(Yh guestFn_op_create)e YbT en ->Yhxl e ev rec en) ->YaB e ev rec ->Yad e ev ->Y7 e -> (forall u2 last2 exn,reached(Yh guestFn_op_create)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEy _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfXg _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfXh u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yp9 e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yhxo en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhE e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YhE e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhxn en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhE e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOh post w' e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QGa.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhE e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfxA u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
Theorem Yi8l {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yea(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) -> (forall en,reached(Yh guestFn_op_create2)e YbT en ->Yhxl e ev rec en) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create2)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yg9 _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfXn u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yp9 e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhxn en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhE e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOh post w' e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QGa.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhE e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfxA u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGa.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi8m {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yea(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) -> (forall en,reached(Yh guestFn_op_create2)e YbT en ->Yhxl e ev rec en) ->YaB e ev rec ->Yad e ev ->Y7 e -> (forall u2 last2 exn,reached(Yh guestFn_op_create2)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEy _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfXg _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfXn u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yp9 e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yhxo en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhE e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YhE e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhxn en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhE e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOh post w' e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QGa.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhE e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfxA u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QcMs.
Module QcMt.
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
Import BBCall QqZ QBJ QrA QT QU QkL QbFB QcMs QbS3 QlQ QbZ QaF Qao QfE QbI Qkt Qqf QQ Qbd QJ QbD Qab Qaj QgM QY QN QG QdY Qri Qas.
Import Q7s.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition pair_ready(d:bool) {F}(e:state 64 F)ev rec:=Yea(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ (forall en,reached(YfF d)e YbT en ->Yhxl e ev rec en) /\ (forall u2 last2 exn,reached(YfF d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem Yi8n {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Y7O s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(Yg9B s t ev rec(n2w 240)(fun z=>Y7O s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->YdL s z ev rec/\Yjj z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXi _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8j start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXj _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8k start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem Yi8o {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Y7O s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(Yg9B s t ev rec(n2w 245)(fun z=>Y7O s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->YdL s z ev rec/\Yjj z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXi _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8l start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXj _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8m start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
    End QcMt.
Module QcMu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez QT Qab QJ Qau QaT.
Import Parameters.
Open Scope N_scope.
Local Abbreviation mark_created:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
End QcMu.
Module QcMv.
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
Import QT QcLR QcLU QcLS Qao QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLb.
End QcMv.
Module QcMw.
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
Import Qg1 QJ QN QG Qmo Qaq QT Qab Qqf QbD QaF Q7s.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaI Qbr QaR Qa5 FrameIterationWork BBCopy QbZ Qao.
Import ListNotations.
Import BBCall.
Import QdU Q1E.
  Import QcMX QkL QbZ Qkt.
Import Qri QBJ.
Definition Yi8p(d:bool) {F}(e:state 64 F)ev rec:= (d=false ->forall site args,YN site(strlit "get_account")args ->YcQ(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\ (forall en,reached(YfF d)e YbT en ->Yhxl e ev rec en) /\ (forall u2 last2 exn,reached(YfF d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Definition pair_entries {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev -> (reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->Yi8p false e ev rec) /\ (reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->Yi8p true e ev rec).
End QcMw.
Module QcMx.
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
Import Qg1 QJ QN Qmo QT Qab Q7s.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaI Qbr QaR Qa5 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import BBCall.
Import Q1E.
  Import QkL Qkt.
Import Qri QBJ.
Import QdU.
Definition Yi8q(d:bool) {F}(e:state 64 F)ev rec:= (forall en,reached(YfF d)e YbT en ->Yhxl e ev rec en) /\ (forall u2 last2 exn,reached(YfF d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QcMx.
Module QcMy.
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
Import Qg1 QJ QN Qmo QcMA QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qqe QaI Qbr QaR Qa5 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import Q3j QLX.
Import QcMB.
Import BBCall QWy QRG.
Import QcMD QcMF QcMH QcMM Q0Q QVb QbWm Q1E QcMN.
Import Qji.
  Import QBJ QcMe.
Import QcLz QdU.
Import QcLR QcLi QcLS QcLW.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcMy.
Module QcMz.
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
Import QcLc QcLW Qg1 QJ QN Qmo QcMA QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qqe QaI Qbr QaR Qa5 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import Q3j QLX.
Import QcMB.
Import BBCall QWy QRG.
Import QcMD QcMF QcMH QcMM Q0Q QVb QbWm Q1E QcMN.
Import Qji.
  Import QBJ QcMe.
Import QcLz QdU.
Import QcLR QcLi QcLS QcLW.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcMy QcMv.
End QcMz.
Module QcN0.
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
Import BBCall BBCopy QdU QkL QcLi Q7s QcLj QcLR QcLS QcLW Q74 Qg1 QaF FrameIterationWork Qa5 Qao Qbp Qah Qbr QaR QQ QaI Qac QT5 Qai QJ Qab QY QN QG Qmo Qri QcMx.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi8r ev(en:RunState):=YU3(before_mark gc_m1 YbT)en(strlit "get_account")Y8p/\ (forall s,reached YbT en gc_col s ->YU3 gc_col s(strlit "increment_nonce")Yi3r) /\ (forall s,reached YbT en Yhq s ->let root:=before_mark gc_m2 Yhq in Yi4e s ev/\ YU3 root s(strlit "is_account_alive")Y8p/\ YU3 root s(strlit "account_deployable")deploy_seed).
Definition inputs92(d:bool) (e:RunState)ev rec:= (forall en,reached(YfF d)e YbT en ->Yi8r ev en) /\ (forall u2,reached(YfF d)e Yc4 u2 ->tail_sites e ev rec u2).
Lemma Yi8s input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz a(YfF d)e ->inputs92 d e ev rec ->Yi8q d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(Yi43 input ctxt s0 k lower a u u2 last2 e ev rec exn D U P Site(reached_trans _ _ _ _ _ _ Rd At)Body Low Fr Gap(T u2 At)I Run). }
intros en At.
destruct(G en At)as(Get&Inc&Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
exact(Yi3m input ctxt s0 k lower a u en e ev rec gc_m1 YbT site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f.
exact(Yi3t input ctxt s0 k lower a u s e ev rec gc_col site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(Yi4g s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(Yi4W input ctxt s0 k lower a u s e ev rec gc_m2 Yhq site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(Yi4U input ctxt s0 k lower a u s e ev rec gc_m2 Yhq site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcN0.
Module QcN1.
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
Import BBCall BBCopy QdU Qg1 FrameIterationWork Qa5 Qao Qbr QaR QaI QJ Qab QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcN0.
End QcN1.
Module QcN2.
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
Import BBCall BBCopy QdU Qg1 QbZ FrameIterationWork Qa5 Qao Qbr QaR QaI QJ Qab QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcN0 QZ Qla.
Import QcN1 Qhr QbjO Qcq QaG.
  Lemma Yi8t(s:RunState)ev rec msg bs pl rows n bo arr tx log builder other fence first:YmJ bs pl rows n bo arr tx log builder other fence first s ->YaB s ev rec ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&Mem)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YE in E,E2;rewrite E2 in E;injection E as<-.
destruct(Ygpg s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_&_&A&_).
destruct Mem as(_&_&Link&_).
intros hp P;destruct(A hp P)as(q&H&R).
exists q;split;[|exact R].
rewrite<-L,<-H,!Ybs,Link;reflexivity.
Qed.
End QcN2.
Module QcN3.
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
Import QcLc.
Import BBCall BBCopy QdU QkL QcLR QcLS QcLW Qg1 FrameIterationWork Qa5 Qao Qbp Qbr QaR QaI QJ Qab QN Qmo Qri.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcN0.
Import QcN1.
Import QcN2 Qyq.
Definition Yi8u(d:bool)(e:RunState):= (forall en,reached(YfF d)e YbT en ->forall s,reached YbT en gc_col s ->YU3 gc_col s(strlit "increment_nonce")Yi3q) /\ (forall u2,reached(YfF d)e Yc4 u2 ->YU3(before_mark Ytf Yc4)u2(strlit "increment_nonce")Yi3q/\ forall w last ex,tail_active u2 ->reached Yc4 u2 Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4I w).
End QcN3.
Module QcN4.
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
Import Qcz QjN QT QkL Q7s QcLR QcLU QcLS Qyq QaF Qao Qbp Qah Qkt Qtp QQ Qac Qai QJ QY QN SiteTracker QG.
Import QaN Qab QaD QcLW QhD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Lemma Yi8v input ctxt s0 k lower(a u h last o:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yc4 h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YU3 prefix h(strlit "increment_nonce")Yi3r ->qbb o ev rec h ->evaluate(Yc4,h)=(Some(panSem.Return v),last) ->exists w mid,reached Yc4 h Yio w/\qbb o ev rec w/\ evaluate(Yio,w)=(None,mid) /\Yl last=Yl mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:Yhxh o ev rec prefix h YUJ).
{ intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi42 input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi3x input ctxt s0 k lower a u h o ev rec Ytf Yc4 site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(Yg9 _ _ _ _ sc_cut _ _ _ _ _(reached_root Yc4 h)Run)as(w&lst&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhxi h pre o ev rec _ None YUJ tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Yp9 o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(YaE Yio _ _ _ _ eq_refl Bind)as(m&Sc&Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(Yj6 _ _ _ _ Ret))))).
Qed.
End QcN4.
Module QsQ.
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
Import QcLc.
Import Qhr QbSE Qg8 BBCall BBCopy QqZ Qoy QdU QcM QZ QkL QcLw QcMg QcM0 QcMi QcMq QcMn QcMr QcMt QcMf QcLm QcMd Q74 Qg1 Qaw QbZ Qan QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qah QaJ Qcs QyX Qgy QbEz QbF0 Qcm Qtj Qqf Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qab Qaj QY QN QCO QG Qap Qmo Qsw Qri QcN0 QcN2 QcN3.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi8w(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi8u d e.
Import Qsw.
Theorem Yi8x input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yi8w start lower ->Yi6K start lower(fun v=>v=240 \/v=245) (Y7O).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->reached QG.entry_call start(YfF d)e ->Yl e=Yl a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8G input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(YfF d)e YbT en ->reached YbT en Yhq w ->Yi4e w ev/\Yi4h w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi8D input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y6F a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfF d)e YbT en ->reached YbT en branch t -> (branch=gc_col \/branch=Yc4) ->Yi8Z t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi8h input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi8i w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
apply(Yi8s input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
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
destruct Eop as[E|E].
- assert(Fa:eval a Yar=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi8n start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready false e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yar=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi8o start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready true e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
Theorem Yi8y input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yi8w start lower ->Yg9l start lower ->Yg9c start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg52 start x y u pc Bx Run Ey P2).
exact(Yi8x input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End QsQ.
Module QOI.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN QbE Qav QN QT QWH Qbo.
Import string.
Import QzQ QkL Qyq QjN QgU QRO.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition Yi8z f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(YaG start_mark Yi8z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Inductive start_spine:prog 64->Prop:= |start_here:start_spine YWC|start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b) |start_seq a b:Ytf(Seq a b)=false ->excludes_site start_mark Yi8z a=true ->start_spine b ->start_spine(Seq a b) |start_bind k sh f args b:Yi8z f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine Yc4.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.
Lemma Yi90 {F} s f args b ls rt w:code s=Yi ->QJ.entry_call s f args b ls rt ->Yi8z f=true ->reached b(set_locals ls(dec_clock s))Yio(w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(YeL start_mark Yi8z start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(YaS start_mark Yi8z start_excluded b(set_locals ls(dec_clock s))_ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.
Lemma Yi91 {F} p(s w:state 64 F):start_spine p ->code s=Yi ->reached p s Yio w ->caller_path Ytf YWC w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;destruct(Ya4 _ _ _ _ Reach)as[(Bad&_)|(q&u&Edge&Tail)];try discriminate Bad;pose proof(YfB _ _ _ _ C Edge)as Cu.
- unfold YWC in Edge;inversion Edge;subst.
+destruct(Ya4 _ _ _ _ Tail)as[(_& ->)|(b&v&Enter&Next)];[apply at_mark;reflexivity|].
unfold Yio in Enter;inversion Enter;subst;exfalso.
eapply Yi90;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(b&v&Enter&Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+pose proof(YaS start_mark Yi8z start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+eapply after_seq;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+exfalso;eapply Yi90;[exact C|eassumption|exact H|exact Tail].
+eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.
Example begin_excluded:forallb(YaG Ytf Yi8z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine Ytf Yi8z Yc4=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi92 {F}(s w t:state 64 F):code s=Yi ->reached Yc4 s Yio w ->reached Yc4 s YWC t ->w=t.
Proof.
intros C At Other.
exact(YccJ Ytf Yi8z begin_excluded Yc4 s w t YWC begin_spine C eq_refl(cut_path_reaches _ _ _ _ _(Yi91 _ _ _ start_spine_checked C At))Other).
Qed.
Lemma Yi93 {F}(s w last:state 64 F)ex:code s=Yi ->reached Yc4 s Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->exists t,evaluate(Yc4,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(YWC,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold YWC;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(Ykm _ _ _ _ _(Yi91 _ _ _ start_spine_checked C At)_ _ B)as(t&Done&_).
now exists t.
Qed.
End QOI.
Module QLI.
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
Import QHE QgW QzQ QJb QAB QdU QU QkL Qan Qaa Qao QaG Qvg QDn QQ QyU QJ QN Qdm Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition Yi94(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,YH ev/\YE s ev/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca.
Lemma Yi95(s t:S)ev:Yi94 s ev ->gas_step s t ev ->Y1j s t ->Yi94 t ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Yi59 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ymg bs tx msg fence first s t sender Pass Key) (conj _(conj Floor(conj _(YTI s t bs tx msg fence first ca Pass Created))))))))).
- unfold YE;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Ysn s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Lemma Yi96(s t:S)ev r:mapped s ->YE s ev ->Yq1 r ->evaluate(Yc4,s)=(r,t) ->exists u last,reached Yc4 s(YOn false)u/\gas_step s u ev/\Y1j s u/\ evaluate(YOn false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YOn false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YOn false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached Yc4 s(Seq store(YOn false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:YgYX ev store)by(apply YgYa;vm_compute;reflexivity).
assert(L:Y1j s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(Tail)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End QLI.
Module QLA.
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
Import Parameters SourceSemantics.
Import extra.
Import QbZO QgW QUl QbfI QxL Qbfi QbZC Qbf8 QdU QE2 Qb3 QeB QT QD4 QU QcLK Qan QaF Qah Qvg QQ QbO Qac Qai QJ Qab Qaj QY QN Qdm QG Qar Qbs Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi97 input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybw t bs pl rows n bo arr tx log builder msg fence first/\ Ycc en t bs tx msg fence first/\ (forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YX1 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:YoB tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgS1 en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&Msg).
pose proof(YgSO en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj(fun X H=>proj1(proj2 Step X H))Msg)).
- destruct(Ygfu en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&Keep&High&Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem Yi98 input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall a,YA msg 176 a ->memory t a=memory s a) /\ Tables t/\Ycc s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ycc s z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory s a)).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycc g z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YXe input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Ycf g z _ _ _ _ _ _ Keep Created).
- split;[|intros a C;rewrite(Words a C),(f_equal memory E:memory g=memory s);reflexivity].
exact(Yfa s g z _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Ycf z u _ _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi97 input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as(Final&Keep&Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yn in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
unfold YA in C;lia. }
split;[exact(Yeg last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(Yfa s z t _ _ _ _ _ Rz _).
refine(Yfa z u t _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))_).
exact(Yfa u last t _ _ _ _ _ Keep(Ya3 last t _ _ _ _ _ End)).
Qed.
Theorem Yi99 input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ycc s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(Yi98 input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End QLA.
Module QcN5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QMg QzQ QNu QKf QAB QZ QU QkL QcLc QOI Qyq QbZ Qan Qao Qbj QaG QQ Qac QJ QY QnA QN Qdm Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9A(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:mapped s ->reached Yc4 s Yio w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->YH ev ->YaB s ev rec ->Y0X s a ->Ybw a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yci a bs tx msg fence first ca ->Yi4I w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:Yq1(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YE in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ygfj a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygg9 x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi92 s w site(proj1 M)Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(YggD a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(Ycf a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yjg a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End QcN5.
Module QcN6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QMg QzQ QNu QKf QAB QZ QU QkL QcLc QOI Qyq QbZ Qan Qao Qbj QaG QQ Qac QJ QY QnA QN Qdm Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qb3 QdU.
Definition Yi9B(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,Ybw s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yj s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca/\ Yj s m 16=panSem.Word sender/\Ycv bs tx msg fence first s sender/\ Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Definition Yi9C(s w:S):=Yi9B w/\exists a,reached Yc4 s(nonce_tail false)a/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").
Theorem Yi9D(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached Yc4 s Yio w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->YH ev ->YaB s ev rec ->Y0X s a ->Ybw a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yci a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->Yi9C s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:Yq1(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YE in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ygfj a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygg9 x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi92 s w site(proj1 M)Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:Ycc a site bs tx msg fence first).
{ intros owns R.
refine(Yjg a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(YggD a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Ycf a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Ycf a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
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
Import QgW QxL QzQ QAB QdU Qb3 QeB QU QkL QLI QE8 QcLc QB0 QLA QcN5 QOI Qyq QbZ QaF Qah QQ QbO Qac Qai QJ QY QN QkG QG.
Import ListNotations.
Theorem Yi9E input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->Yi94 s ev ->YaB s ev rec ->reached Yc4 s Yio w ->evaluate(Yc4,s)=(Some(panSem.Return v),last) ->Yi9C s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(Flow:Yq1(Some(panSem.Return v)))by(left;now exists v).
destruct(Yi96 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi95 s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YgfS x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoA x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi99 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YoA fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Ycf en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9D s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(Yfo s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi3n en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Ycf fin after _ _ _ _ _ _(Ya3 fin after _ _ _ _ _ Out) (Ycf en fin _ _ _ _ _ _ Keep R)).
Qed.
End QcN6.
Module QcN7.
Import Base.
Import words.
Import panSem.
Import QaC QZ QkU Qaa Qcv Qbi QaL QUZ Qar Qau QaT Qae QkR Qa0 Qfj.
Import Qbck QdS QbC.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yi9F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop rec:Yam s bs pl rows n bo arr tx log builder msg fence first ->window_output s t hp stop bs rec ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec).
Proof.
intros Tables[Ptr Stop Al(Span&Limit)G Domain Byte Keep High]Floor Rows.
assert(Owned:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&Before&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(Yh7 s t tx Floor);intros spec Member;exact(RecordCell _(transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap&row&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first spec(Yq row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya8 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(Yrr t hp stop row Span).
apply(YeM s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Low Wide b len Seg)as(Min&Len&Top).
specialize(Apart _ _ b len Owned Seg).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YA in Cell;apply Keep;lia.
Qed.
End QcN7.
Module QcN8.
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
Import Qbcj Qbck QT Qan Qah QQ Qac Qai QJ QN QG Qb3p Qae.
Import Qbcl QcLf Qbcp Qbca Qb9o QqV QY Qab Qao QU QbO QgS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Import QcMj Qgy Qbcg Qbcd QdU Qtj QnN QaG QyU.
Import QbfJ QbfK Qdm Qaj QcN7.
Theorem Yi9G input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YE s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Ybw t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yeg s t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoG s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yeg s x _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(Ygfw x y bs pl rows n bo arr tx log builder msg fence first key r Mx Ixx Kx(fun hp row=>Ygfx x bs 72 20 key hp row Bx)Mark)as(Iy&_).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4Q input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxK ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxK;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgZJ input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yeg y a _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout&Ind&Fields&Links).
pose proof(Yi9F a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf&Tl).
pose proof(YgZ2 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(Yi8U a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(YfE y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb&_&Ib) &_).
exact(Yeg b t bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
End QcN8.
Module QcN9.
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
Import QT QU Qao QSf Qah QQ QbO Qac Qai Qaf QJ Qab QnN QY QN QG QaT.
Import SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLR QcLg QcLh Qbca Qfn QbO QY QnN Qan QU QcN8 QUl Qdm Qaj.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMk QcM2 Qgy QgW QdU QbaH Qb3 QSf QaG Qtj Qa9.
Theorem Yi9H input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YE en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Ybw z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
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
pose proof(Ycf en e bs tx msg fence first target(Ya3 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi5r input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Ycf e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWf mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YE x ev).
{ change(YE mid ev);unfold YE;rewrite(YtR e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YMm e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Y0W input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yeg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)eq_refl CeKey Sponge Get ltac:(lia))as(Mid&_).
pose proof(Yi9G input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoG mid x _ _ _ _ eq_refl Bk)Ixx(Yeg mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(Yeg last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End QcN9.
Module QcNA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QY8 QbgH QdU QT QcM2 QcMb QcMc Q74 Qan Qaa Qao QaG QQ QbO Qac QyU QVb Q0p QJ Qab QN Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU Qlf QbeB QgW QcLm.
Import QcMm SiteTracker QHE QJb QcLS QcLR.
Import Qvg Qbs Qdm QE2 Qad Qae.
Definition Yi9I(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YE s ev/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")addr/\Ycv bs tx msg fence first s addr/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Lemma Yi9J(s:S)hit:mapped s ->Yi9I s ->YU3(nonce_part hit)s(strlit "increment_nonce")Yi3q.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0&J&Floor)site args x p ls rt Here Route Enter.
destruct(Yi8Y s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x)).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
assert(F:table_heap_frame s c hp hp).
{ constructor.
- exact Ptr.
- change(Yn x hp);unfold Yn;rewrite G;exact Ptr.
- exact Align.
- split;[apply N.le_refl|exact Lim].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))G).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))G).
- exact D.
- exact B.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia. }
destruct Ix as(R&Reads&Fields&Links).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
refine(conj(Ysn s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F) (conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(Ycf s c _ _ _ _ _ _(fun X H=>proj1(Yxq s c _ _ _ _ _ hp hp F X H))Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End QcNA.
Module QcNB.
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
Import Qbw QHE QVL QgW QJb Qb3 QT QU QcLm Qaa QaG Qtj QQ QyU Q0p Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcMl QcMn QdU Qa9 Qan Qgy Qao.
Import QcN9 QcNA Qdm Qvg Qbs Qae Qad.
Definition Yi9K(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\Yd2 s bs pl rows n bo arr tx log builder msg fence first/\ Yci s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yal bs tx/\YH ev/\YE s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma Yi9L input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9K d s ->QJ.entry_call s(strlit "account_deployable")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->Yi9I(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya3 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8X input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Ycf s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9H input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Ycf s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yeg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yeg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)Floor)))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymg bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya3 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi9M(d s t:S)ev:Yi9K d s ->YE s ev ->gas_step s t ev ->Y1j s t ->Yi9K d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi59 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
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
End QcNB.
Module QcNC.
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
Import Qbf QgW Qb3 QT QU Qan Qah Qgy Qtj QQ QbO Qbd Qac Qai QJ Qab QY QN QG Qay QcLP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Import QbfK Qdm QcNB Qaj QVL QcLe QcLP SiteTracker Qbw QdU QaG Qtj Qao.
Theorem Yi9N input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YD bs) ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first key ->Ya en(strlit "addr")key ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Ybw z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka Tables.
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
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yl z=Yl last)by(rewrite<-Out;reflexivity).
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(YfE en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf en x bs tx msg fence first key(Ya3 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlT x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
destruct(Ygfy input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key D Site U P ltac:(lia) (Yeg en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)Floor Arg Tx Bl B)as(Post&_).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
exact(Yeg last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ez)(f_equal memaddrs Ez)(f_equal be Ez) (Yeg y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi9O input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9K d s ->QJ.entry_call s(strlit "is_account_alive")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi9K d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4P input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Ycf en z bs tx msg fence first ca Pass(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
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
End QcNC.
Module QcND.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHE QVL QJb QcLm QQ Qbd Qkz QjZ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import QbcE QcMh QkL QJ QY Qb3d QaN QcMp QcMn QcMo QaF QG QbO Qai Qac QcMq QcNC QcNB QcNA QxL QeB.
Theorem Yi9P input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbT en Yhq w ->evaluate(Yuy,w)=(None,s) ->Yi9K a s) ->Yi9I t.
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
pose proof(Yi9O input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi8g ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9M a q x ev Post Active Gas Names)as X.
unfold YG7 in PathX,Reach.
destruct(Ye3X _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yi9L input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcND.
Module QsS.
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
Import BBCopy QqZ QdU QcM QZ QkL QcNA Qyq Qg1 QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qgy Qbr QaR QQ QaI QjO Qac QaA QJ Qab QY QN QCO QG Qap Qmo Qri QsQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9Q(d:bool)(e:RunState):= (forall en,reached(YfF d)e YbT en ->forall s,reached YbT en gc_col s ->Yi9I s) /\ (forall u2,reached(YfF d)e Yc4 u2 ->Yi9I u2/\ forall w last ex,tail_active u2 ->reached Yc4 u2 Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4I w).
Definition Yi9R(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi9Q d e.
Lemma Yi9S start lower:mapped start ->Yi9R start lower ->Yi8w start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9J s true(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9J h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End QsS.
Module QsV.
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
Import BBCopy QqZ QVL QdU QcM QZ QkL QcNB QcND QcNA QcMi Qyq Qg1 QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qgy Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qab QY QN QCO QG Qap Qmo Qri QsS.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9T(a:RunState)(d:bool)(e:RunState):= (forall en,reached(YfF d)e YbT en ->forall w s,reached YbT en Yhq w ->evaluate(Yuy,w)=(None,s) ->Yi9K a s) /\ (forall u2,reached(YfF d)e Yc4 u2 ->forall w last ex,tail_active u2 ->reached Yc4 u2 Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4I w).
Definition Yi9U(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi9T a d e.
Lemma Yi9V input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi9U start lower ->Yi9R start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(YfF d)e YbT en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) ->Yi9I t).
{ intros en branch t V R Arms.
exact(Yi9P input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi8T d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
End QsV.
Module QcNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QVL QgW QZ QkU QT QU QcLl Qla Qaa Qao Qgy Qtj QQ Qbn Qab Qaj Qcv QDj QrW Qbi QaL QN Qar Qdm Qau QqV QaT Qae QdS QbA QkR Qa0 Qfj QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma Yi9W {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb6 s tx ->(forall spec,List.In spec tx_rows ->Ygq s tx spec) ->Yj s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj s msg 32/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ Yb6 t tx/\(forall spec,List.In spec tx_rows ->Ygq t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpM s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yk7 s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(YfH _ _)Away base len Own));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yj;apply(W _ _ _ L Le End(proj1(YfH _ _)Away _ _ Own)).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YMN s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yh7 s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->Ygq s tx spec ->Ygq t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yn in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yrr t hp stop q(proj1 Span)).
apply(YeM s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybo s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.
Theorem Yi9X {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yuy,s)=(None,t) ->Ybw t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4c s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yid s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
destruct(Yeg s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_&_&TF&Links).
destruct(Yi9W en fin bs pl rows n bo arr tx log builder msg fence first(Yq r)ca(n2w 1)rv Rm TF Links SlotE Me Tab Key V SetCall)as(_&_&Tfin&Lfin).
destruct(Y9u s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)as(_&_&It&_).
destruct(YfE t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)as(Rf&_&Read).
exact(Yeg fin t bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
Qed.
End QcNE.
Module QcNF.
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
Import QVL QgW QZ QT QU QcLR QcLl Q74 Qla Qan Qcq Qao QaG Qgy QsJ QQ Qbn Qkz QJ Qab Qbv QjZ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qa9 QdU QcLm QcMo QFv QcNE QcNB Qdm.
Definition Yi9Y(a s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yj s ev 168=Yj s msg 152/\Ykv s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd2 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma Yi9Z(a s t:S)ev:mapped s ->Yi9Y a s ev ->evaluate(Yuy,s)=(None,t) ->Yi9K a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y9u s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi4c s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(Yi9X s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ymg bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YE;rewrite(f_equal globals Exit:globals t=globals fin), (YYd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YYd en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcNF.
Module QsN.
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
Import BBCopy QqZ QVL QdU QcM QZ QkL Qyq Qg1 QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qgy Qbr QaR QQ QaI QjO Qac QaA QJ Qab QY QN QCO QG Qap Qmo Qri QsS.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QsV QcNF.
Definition Yi9a(a:RunState)(d:bool)(e:RunState):= (forall en,reached(YfF d)e YbT en ->forall w,reached YbT en Yhq w ->exists child,Yi9Y a w child) /\ (forall u2,reached(YfF d)e Yc4 u2 ->forall w last ex,tail_active u2 ->reached Yc4 u2 Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4I w).
Definition Yi9b(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi9a a d e.
Lemma Yi9c start lower:mapped start ->Yi9b start lower ->Yi9U start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(Yi9Z a w s child(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
End QsN.
Module Q4Z.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw QY8 QbgH QdU Qb3 Qku QZ QT QkL QcM2 QcMb QcMc Q74 Qan QaF Qaa QbL Qao QaG Qgy Qtj QQ QbO Qa9 Qac QyU QVb QT5 Q0p Qai QJ Qab QY QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QSf Qlf QbeB QcM0 QgW QcLm Qla QcNF QFk QUl Qdm Qvg Qbs Qae Qaj.
Definition YKN(a h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YE h ev/\empty_word h/\ Yd2 h bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yal bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yj h ev 168=Yj h msg 152/\ Ybw h bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Theorem Yi9d input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YKN a h ev bs tx msg fence first ->reached YbT h Yhq w ->Yi4e w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Yi9Y a w ev).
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
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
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
End Q4Z.
Module QcNG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QT QcLz QkL QcM9 QU QgW Qbcs QcMa QkG QcMd QZ Qab QcMY QcMe QcM3 QcMf QcM8 Qan QaF Qao Qcm Q4F Qqf QQ Qa9 QT5 Qai QJ QbD Qaj QY QN QG Qri QcM0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q4Z QdS QkR Qa0.
Lemma Yi9e input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfF d)e YbT en ->Yb6 en tx/\ forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yea(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfF d)e YbT en ->Yi8F en/\ (Yj e ev 168=Yj e msg 152 ->YKN a en ev bs tx msg fence first) /\ Yi5X e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8E start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi3W input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5W start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YZv d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6C e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6D input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi5t ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y6F pre en msg Frame(Links H))|]. refine(Yi83 e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcNG.
Module QcNH.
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
Import QbdG QBJ Qbuj QTd Qbcx Qbcw Qbcs QOi QBu QZ QT QcLx QcLy QcM5 QcM3 QcM6 QkW Qan Qao Qcm Q4F Qqf QAF QQ Qfd Qac QyU Qaq QJ QbD Qaj QN Qaa QvH QcM7 QG Qae Qad QcM0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcM8 QcN7 Qbck Qdm Qds Qvg Qbs Q0p.
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition Yi9f builder(x:S):=rjbL e ev rec x/\(Yi5s ev bs pl rows n bo arr tx log msg fence first builder x/\ Yj x ev 168=Yj e ev 168/\Yj x msg 152=Yj e msg 152/\Yi5X e x msg) /\ Ybw x bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi9g builder(x z:S):Yi9f builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->Yi9f builder z.
Proof.
intros(Ix&L&R&Reads&Fields&Links)Iz C W.
pose proof(Yi69 e ev rec bs pl rows n bo arr tx log msg fence first builder x z(conj Ix L)Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct C as((D&B&G&Keep) &_).
refine(Ysn x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold Yn;rewrite G by(unfold YmO;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold YmO;cbn[List.map List.In];tauto.
- apply G;unfold YmO;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma Yi9h builder second early:mapped e ->Yb5 e Yc2 Yc1 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y5X(creation_cut early second)e(Yi9f builder).
Proof.
intros M Layout Floor Fe Gap.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as(Ix& (Live&A&B0&Link) &R&Reads&Fields&Links).
assert(Window:window_output x z hp(Yac hp size)bs(n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold YgZA in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(Yi9F x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf&Tl).
pose proof(Yi5v ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(Yi60 x z e ev rec hp _ Fe Gap Out Ix) (conj(conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Yde x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi5v ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi5Z x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&Roof&_).
change(w2n ev+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgaY e en second _ M Layout(YgZZ early second e en f args Visit))as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgZl x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yi9i builder(start:S) (second early:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e Yc2 Yc1 YG -> (second=false ->forall site args,YN site(strlit "get_account")args ->YcQ(creation_prefix second)e(Yi9f builder)site(strlit "get_account")args) ->Yea(creation_cut early second)e(Yi9f builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yi9h builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=Yi9f builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(Yi9g builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YPv x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yjs(sender_pair second 2)(effect_function(Yi62 second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yjs(sender_pair second depth)(effect_function(Yi62 second)5)q=true ->Yea(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YBq(creation_cut early second)e Q T _(YpQ _ _ Q T(Yi62 second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6A e early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6A e early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(Yi9g builder x z(conj Ix Len) (YGx start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi68 start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5Q start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhBY in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi9g builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi67 ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi9g builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi66 ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi63 _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcNH.
Module QcNI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QdU QT QcLz QcM2 QcM3 QcM4 QcM8 Qoo Qan QaF Qao Q4F QsJ QQ Qa9 Qac Qai Qaq QJ QbD QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcM9 QcNH Qdm QUl QFk.
Lemma Yi9j input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(Yi9f e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(Yi6D input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YsY a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yeg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi3X input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(Y0W input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QcNI.
Module QcNJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QT QcLz QkL QcM9 Qbcs QcMa QcMd Qab QcMY QcMe QcM3 QcMf QcM8 Qan QaF Qao Qcm QQ Qa9 Qai QJ Qaj QY QN QG Qri.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q4Z QdS QkR Qa0 QcNH QcNI Qdm.
Lemma Yi9k input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yb6 e tx -> (forall spec,List.In spec tx_rows ->Ygq e tx spec) ->forall en,reached(YfF d)e YbT en ->Yb6 en tx/\ forall spec,List.In spec tx_rows ->Ygq en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YZv d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:Yi9f e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:Yi9f e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(Yi9i e ev rec bs pl rows n bo arr tx log msg fence first builder start d false C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(Yi9j input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(Yeg pre en bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QcNJ.
Module QcNK.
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
Import Qbw Qlt QbcE QVL QgW QxL QJb QdU Qb3 QeB QT QU QkL QLI QcMl QcNC QcN9 QcNB QcMh QcMq Qb3d QaF Qtj QQ QbO Qbd Qac Qai QJ QY QN Qdm QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Lemma Yi9l input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9K d s ->QJ.entry_call s(strlit "account_deployable")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,Yi94(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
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
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yeg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YTI s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ymg bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem Yi9m input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbT en Yhq w ->evaluate(Yuy,w)=(None,s) ->Yi9K a s) ->exists child,Yi94 t child.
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
pose proof(Yi9O input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi8g ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9M a q x ev Post Active Gas Names)as X.
unfold YG7 in PathX,Reach.
destruct(Ye3X _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yi9l input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcNK.
Module QcNL.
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
Import QgW QxL QzQ QAB QdU Qb3 QeB QU QkL QLI QE8 QcLc QB0 QLA QcN5 QOI Qyq QbZ QaF Qah QQ QbO Qac Qai QJ QY QN QkG QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yi9n input ctxt s0 k lower(d u s w last:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->Yi94 s ev ->YaB s ev rec ->reached Yc4 s Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4I w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(Yi93 s w last ex(proj1 M)Sc Fault)as(t&Run).
assert(Flow:Yq1(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(Yi96 s t ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi95 s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YgfS x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoA x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi99 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YoA fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Ycf en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9A s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(Yfo s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi3n en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
End QcNL.
Module Qsj.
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
Import Qhr QbSE Qg8 BBCall BBCopy QqZ QdU QcM QZ QkL QcM0 QcMi Qg1 Qaw QbZ Qan QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaJ Qcs QyX Qgy QbEz QbF0 Qcm Qtj Qqf Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qab Qaj QY QN QCO QG Qap Qmo Qri QcN0 QcN2 QcN3.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QsN QcNG Q4Z QcNF QdS QkR Qa0 Qcj QbI QaG QcNJ Qdm QcNB QVL QcNK QcNL QcMi QkL.
Definition Yi9o(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb6 a tx/\ (forall spec,List.In spec tx_rows ->Ygq a tx spec).
Lemma Yi9p input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yi9o start lower ->Yi9b start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(Yma start x Yb7 lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YE x ev)in Act;unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeg a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(Yi9k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9e input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfF d)e YbT en ->forall w,reached YbT en Yhq w ->Yi9Y a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9d input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y6F a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex(child&r&Stack)Sc Fault.
destruct(Yi8T d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbT en Yhq b ->evaluate(Yuy,b)=(None,s) ->Yi9K a s).
{ intros b s R RunW;exact(Yi9Z a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(Yi9m input ctxt s0 k lower a u en h Yc4 D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YE in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(Yi9n input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
Qed.
End Qsj.
Module QiK.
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
Import Qhr QbSE Qg8 BBCall BBCopy QdU QcM QZ QkL QcM0 QcMi Qg1 Qaw QbZ Qan QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaJ Qcs QyX Qgy QbEz QbF0 Qcm Qtj Qqf Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qab Qaj QY QN QCO QG Qap Qmo Qri QcN0 QcN2 QcN3.
Import QcN6 QcND QcNA Qsj QsQ QsS QsV QsN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QsN QcNG Q4Z QcNF QdS QkR Qa0 Qyq Qcj QbI QaG QcNJ Qdm QcNB QVL QcNK QcNL QcMi QkL.
Definition Yi9q(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi8u d e.
Definition Yi9r(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi9Q d e.
Lemma Yi9s start lower:mapped start ->Yi9r start lower ->Yi9q start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9J s true(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9J h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
Definition Yi9t(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi9T a d e.
Lemma Yi9u input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi9t start lower ->Yi9r start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(YfF d)e YbT en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) ->Yi9I t).
{ intros en branch t V R Arms.
exact(Yi9P input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi8T d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
Definition Yi9v(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->Yi9a a d e/\ forall h,reached(YfF d)e Yc4 h ->tail_active h ->forall w last v,reached Yc4 h Yio w ->evaluate(Yc4,h)=(Some(panSem.Return v),last) ->Yi9C h w.
Lemma Yi9w start lower:mapped start ->Yi9v start lower ->Yi9t start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as((G&T) &_).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(Yi9Z a w s child(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
Definition YAV(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\ YcD bs tx msg fence first x ev/\ Yj a ev 168=Yj a msg 152/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb6 a tx/\ (forall spec,List.In spec tx_rows ->Ygq a tx spec).
Lemma Yi9x input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->Yi9v start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(Yma start x Yb7 lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YE x ev)in Act;unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeg a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(Yi9k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9e input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfF d)e YbT en ->forall w,reached YbT en Yhq w ->Yi9Y a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9d input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y6F a e msg Ea Init))). }
assert(Both:forall h,reached(YfF d)e Yc4 h ->tail_active h ->forall w last v(failed:bool),reached Yc4 h Yio w -> (if failed then evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")v),last)else evaluate(Yc4,h)=(Some(panSem.Return v),last)) ->if failed then Yi4I w else Yi9C h w).
{ intros h V(child&r&Stack)w last ex failed Sc Fault.
destruct(Yi8T d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbT en Yhq b ->evaluate(Yuy,b)=(None,s) ->Yi9K a s).
{ intros b s R RunW;exact(Yi9Z a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(Yi9m input ctxt s0 k lower a u en h Yc4 D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YE in Active,Ev;rewrite Active in Ev;injection Ev as<-.
destruct failed.
- exact(Yi9n input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
- exact(Yi9E input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.
Lemma Yi9y start lower:YAV start lower ->Yi9o start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End QiK.
Module QcNM.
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
Import BBCall QBJ QrA QT QU QbFB QcMs QbS3 QlQ QbZ QaF Qao QfE QbI Qkt QQ Qbd QJ Qab Qaj QgM QY QN QG QdY Qas.
Import QcMt QkL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Yi9z {F}(s z:state 64 F)ev rec op:=exists h value t u last,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\ evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\ Yl z=Yl t/\reached(Yh(Yax op))h Yc4 u/\ qbb s ev rec u/\ evaluate(Yc4,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\Yl t=Yl last.
Theorem YiA0 {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yi9z s z ev rec 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(Yg9B s t ev rec(n2w 240)(fun z=>Yi9z s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->YdL s z ev rec/\Yjj z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXi _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8j start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXj _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8k start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem YiA1 {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yi9z s z ev rec 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(Yg9B s t ev rec(n2w 245)(fun z=>Yi9z s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->YdL s z ev rec/\Yjj z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXi _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi8l start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXj _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi8m start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
  End QcNM.
Module QqA.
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
Import Qc17 Qc16 QcM QT QaF Q5P Qao QbR QaG QbI QQ Qaq QJ Qab QN QbO Qc12.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbWc Qbvr Qhv QbR QaG QbF QAk Qa3 Qc12 Qc1n QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import Qj5 QbZ QC1 Qaa Qgi.
Import QY Qac Qc0r Qc18 Qc1.
Local Opaque Yi guestAst.
  Definition YWx(start d s t:S)ev rec tail lower:=Yd9 s t ev rec/\YfDb(memory t)ev rec tail=true/\ YhMh start d t ev lower/\ exists child fresh kind m,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yjd t fresh ev rec kind m/\Yad t child.
Theorem YiA2(start s d t:S)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yz d ->Yl d=Yl s ->clock t<=clock(snd(evaluate(Yz,d))) ->clock t<=clock s ->YbX start s -> (forall ev rec tail root stack,YaI s ev rec tail ->YaB s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->YWx start d s t ev rec tail lower) ->YbX start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks&Pl&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaI s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)as(Obs&Parked&Sw&child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&Buf).
destruct(YWY start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfDe s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,Yo in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~YE t ev).
{ unfold YE in*;intro A;rewrite Et in A;injection A as<-;lia. }
destruct(Sw Diff fresh Ct)as(Cap&Origin&Ready).
pose proof(Origin t eq_refl End)as New.
refine(YhM4 start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhNl start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep) (conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(YhMb d t ev fresh lower old top(proj1(path_mapped _ _ _ _ M Site))_ Cap _ B).
+intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Site Sub)Low).
+rewrite(f_equal(@globals _ _)Eq:globals d=globals s);exact A.
Qed.
End QqA.
Module QcNN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QQ7 QoF Qag Qav QaF Qcg QbH Qc4 Qfa Qfm Qdh Qaq QJ QaS QaQ QN Qld.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example generic_floor_checked:check_marks[]Yz=true/\Yg2 Yz=true/\ excludes_site YmN YmT Yz=true/\ List.forallb(YaG YgQa writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiA3 {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):code d=Yi ->YZ d bs tx msg fence first owns ->reached Yz d Ybm s ->w2n bs<=w2n addr ->YaK(w2n addr+8)(globals d) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ YaK(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Above Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached Yz d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
split.
- rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)Yz d Ybm s Code ltac:(vm_compute;reflexivity)Site));exact Bs.
- refine(YnV Yz d _ Code NoReset YgQa Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End QcNN.
Module QcNO.
Import QaS.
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
Import QZ QT Qd3 QaF Qaa QbL Qao QaG QbGw QQ QbFy Qjz QJ Qaj QcNN Qbv QY QaQ QN QG Qld Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition quiet_path {F}(d s:state 64 F):=exists f h, (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\ reached Yz d(Yh f)h/\ reached(Yh f)h Ybm s.
Definition YiA4 {F}(d s t:state 64 F):=forall bs tx msg fence first owns,YZ d bs tx msg fence first owns ->Yj t msg 32=Yj s msg 32.
Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,YZ d bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->YaK(w2n addr+8)(globals d) ->memory t addr=memory s addr.
Lemma YiA5 {F}(d s t:state 64 F):quiet_words d s t ->YiA4 d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&TF&FM&Top&Fit&_).
apply(Keep bs tx msg fence first owns R).
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->reached Ybm s(Yh guestFn_frame_start)entry ->mapped entry ->empty_word entry ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->YiO entry cm ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->Yx t=Yx final -> (forall a,w2n a<scratchStart ->memory entry a=memory s a) ->FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->quiet_words d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp bs tx msg fence first owns Rt addr Above Alloc.
destruct(YiA3 d s bs tx msg fence first owns addr DispatchCode Rt(reached_trans _ _ _ _ _ _ AtH Inner)Above Alloc)as(Name&hp&Heap&Bound&High).
change(w2n Yy)with scratchStart in High.
pose proof(YfcQ input ctxt s0 k f h entry child bs hp addr D(reached_trans _ _ _ _ _ _ Site AtH)Kind(reached_trans _ _ _ _ _ _ Inner Start)Act Fr(eq_trans Bs Name) (eq_trans Hp Heap)High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:Ye3 child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yo in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yo in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:YiO entry(Y8(memory entry)child 112)).
{ change(YiO entry(theWord(Yj entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final), (YfZh entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QcNO.
Module QcNP.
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
Import QMx Qbez QFp Qbew Qbev QbgF QGQ Qbg9 Qbg8 QZ QT Qjd Qaa Qao Qbj QaG Qah QbK QQ Qac Qai QJ QaW Qab Qps QY QN Qdm QG Qld.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiA6(en:S)msg:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybw en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ YZ4 en en bs tx msg fence first.
Lemma YiA7 input ctxt s0 k lower(en entry final:S)child cr cm out msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm en ->lower<=clock(snd(evaluate(Ybm,en))) ->YiA6 en msg ->reached Ybm en(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yzn entry child cr cm ->transfer_arguments en entry cm -> (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->Yj final msg 32=Yj en msg 32.
Proof.
intros D start U P Root Time(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&T&J&Rows)At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:Yyf en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready))32(or_introl eq_refl)). }
refine(Ygf3 en bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi6 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YE p child)by(change(YE(Yl p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygf6 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(Ygf9 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End QcNP.
Module QcNQ.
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
Import Qbdo Qc0t Qc0u QMf Qbg6 Qbg9 Qbg8 QZ QT Ql5 Qa2 Qgi Qhv QbZ Qaa QbL Qao Qjt Qbj QaG Q2m QuB QQ QbO Qjq QgE Qx2 QpT Qac Qai Qbn Qqr Qjz QJ Qab Qaj Qk6 QY QN QG Qxp Qld Qae QTU Qas QMx Qc12 Qah Qcq Qjm Qc1 Qaid QbK Qc1d Qc1X QdY Qbtd QbI QcNO QaF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcNP Qc2I.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->(Ymy s \/YA8 s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) -> (YA8 s ->YhOW s t) /\ ((forall root,YA8 s ->YiA6 s root ->Yj t root 32=Yj s root 32) /\ exists child cr msg,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjd t cr ev rec(n2w 1)msg/\ (Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymy s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\ Yj t ev 112=Yj s ev 112/\Yad t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjS ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhMA s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhMD Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:Yjd ready cr ev rec(n2w 1)msg)by(change(Yjd(Yl ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(Yh98 Ybm s ready endcall cr ev rec(n2w 1)msg mark mark2 rv After Mr CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygc8 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YA8 s ->Yzn entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(Yghq s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbP _ _(YbL _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfR5 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuq opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj(PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
refine(YiA7 input ctxt s0 k lower s entry final child cr msg out root D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(YiO entry msg \/Yzn entry child cr msg) /\YE final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yd9 entry final child cr/\ Yj final child 112=Yj entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiO entry msg).
{ exact(YdD2 site entry msg(w2n msg)Room(N.le_refl _)(YA3 site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgcE input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Yghu input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YE;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y6W child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yjd;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yo by lia;lia).
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yj t msg i=Yj site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yo by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdD2 site entry msg(w2n msg)Room(N.le_refl _)(YA3 site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yo;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yo in E by(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yo in E by lia;lia. }
destruct(YdZ9 en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(Yjm opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold Ynv in I;apply Above;rewrite Yo by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yed final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhNH input ctxt s0 k entry final child cr out D Hit Men(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yo by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(YiO entry(theWord(Yj entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(YhNR input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->(Ymy s \/YA8 s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) -> (forall root,YA8 s ->YiA6 s root ->Yj t root 32=Yj s root 32) /\ exists child cr msg,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjd t cr ev rec(n2w 1)msg/\ (Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymy s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\ Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.
Lemma YiA8 input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->(Ymy s \/YA8 s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists child cr msg,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjd t cr ev rec(n2w 1)msg/\ (Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymy s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->YiA4 d s t) /\ Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))as(child&cr&msg&A&C&F&G&H&L&T&Keep&Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(YiA5 d s t(Keep Q d Code At Path)).
Qed.
End QcNQ.
Module QcNR.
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
Import Qbdo Qbg6 Qbg9 Qbg8 QZ QT Qgi QbZ Qaa Qao Qjt QaG QQ QbO Qac Qai Qqr QJ Qab Qaj QY QN QG Qxp Qld Qc12 Qah Qc1 QdY QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqA QcNQ Qc14 Qc17 Qc13 Qc18 Qbwj QbwQ QQ7 QaF QbwT QB8 QbF.
Import ListNotations.
Theorem YiA9 input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Ybm s ->nested_frames root stack((ev,rec)::tail) ->YaB s ev rec ->Yad s ev ->YiV s ev ->Yd9 d s ev rec -> (Ymy s \/YA8 s) ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yx u=Yx t ->YWx start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Ywj input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(YhEh input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(YhFC input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+destruct A as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia].
+intros i I E;subst a;destruct A as([(j&Small&J)|Hi] &_).
*apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
*rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+refine(YhEk s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+split.
*intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(YhMT input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin&Ready&_).
split;[exact(YhMd d t u ev r lower Eq(YhMc input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(YhMg start d u t r _ _ _ At Run(f_equal fst Eq)Origin)|].
intros child A;refine(YhMR t u child r Eq(Ready child _)).
unfold YE in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
*destruct(YiA8 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L&Link&_&_&_&B).
exists child,cr,(n2w 1),msg.
unfold YE,Yjd,Yj;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(Yed t u child Eq B)))))))).
Qed.
End QcNR.
Module QcNS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOQ Qaj QbOP Q5O Qzr QZ QT QU Qlf Qao QaG QfE QaN QQ QN QCE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiAA {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/exists pm,Yj a ev 112=panSem.Word pm/\ (Yfxz ev(pm+n2w 32)%w ->Yj a pm 32=panSem.Word recipient)).
Lemma YiAB {F}(a h en:state 64 F)ev:Yx h=Yx a ->YiAA h en ev ->YiAA a en ev.
Proof.
intros Data;unfold YiAA,Yj;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.
Lemma YiAC {F}(h u en:state 64 F)ev op tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YE h ev ->caller_path Yb4 tgt u(Yh(Yax op))h ->YFr u en ->YiAA h en ev.
Proof.
intros Op M Fr Ev Path(sender&recipient&Caller&To&LocalTo&_).
destruct(YfyA h u ev op tgt Op M Fr Ev Path)as(pm&dest&Ptr&_&Actual&Kind).
unfold Ya in Actual;rewrite LocalTo in Actual;injection Actual as<-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End QcNS.
Module QcNT.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbbz Qbed Qld Qbbx QZ QT Qao QaG QfE QGa QaN QQ QjG QJ Qab Qaj QlC QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate Yi.
Import asm.
Definition YiAD {F}(a en:state 64 F)ev:=exists pm,Yj a ev 112=panSem.Word pm/\YgWw en ev pm.
Lemma YiAE {F} op p(a h t en:state 64 F)ev ret: (op=244 \/op=250) ->Yh(Yax op)=p ->mapped h ->YH ev ->YE a ev ->Yx h=Yx a ->evaluate(p,h)=(Some(panSem.Return ret),t) ->reached p h Ybm en ->YiAD a en ev.
Proof.
intros Op<- M Fr Ev Data Run At.
assert(Args:fst(Ylj(Yh(Yax op)))=fst(Ylj(Ypn op)))by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgO nil(Yh(Yax op))=Some(DecCall(strlit "started")One(strlit "generic_call") (fst(Ylj(Yh(Yax op))))QGa.after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YgX3 op _ h t ret eq_refl Op Args Cut M Run)as(pre&actual&mid&flag&post&fin&_&_&Entry&_&Recipient&_).
pose proof(YgeX op h en actual Op(proj1 M)At Entry)as<-.
assert(Active:YE h ev)by(unfold YE;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm&Slot&Key).
exists pm;split;[unfold Yj;rewrite<-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End QcNT.
Module QcNU.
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
Import QDI QgW QbgT QdU QE2 Qr2 QZ QT QcP Qjd Qan QaF Qao Qbj QaG QbO Qai QJ Qaj QY QN Qdm QG Qba Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiAF input ctxt s0 k lower(d u entry fin:S)child cr m sender key out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d(Yh guestFn_frame_start)entry ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word m ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ybw entry bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word key ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first key ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yx u=Yx fin ->Yci u bs tx msg fence first key/\ (forall i,List.In i[32;152;160] ->Yj u msg i=Yj entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:YnX entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold Ygg;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(Ygit entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry fin child cr m sender key out D U P(reached_trans _ _ _ _ _ _ Site At)Body(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body)) (N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act Cur Fr Low Gap Ptr Order Fresh(conj Tables Id)Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(YbJ _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(Ycf fin u _ _ _ _ _ _ _(Ycf entry fin _ _ _ _ _ _(proj1(proj2 Post))K)).
intros owns R;exact(proj1(YgPE fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold Yj;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post))i I).
Qed.
Definition YiAG(entry:S)m key:=Yj entry m 32=panSem.Word key/\ exists bs pl rows n bo arr tx log builder anchor fence first sender,Ybw entry bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\ w2n YG<=w2n bs/\Yj entry m 16=panSem.Word sender/\ Ycv bs tx anchor fence first entry sender/\Yci entry bs tx anchor fence first key.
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QDI QgW QbgT QdU QE2 QZ QT QcP Qjd Qan QaF Qao QaG QbO Qai QJ Qaj QN Qdm QG QcNU Qbs Qvg Qni Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiAH {F}(s:state 64 F)m anchor:=exists bs pl rows n bo arr tx log builder fence first sender key,Ybw s bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Yj s m 16=panSem.Word sender/\Yj s m 32=panSem.Word key/\ (YcL bs sender \/Yci s bs tx anchor fence first sender) /\Yci s bs tx anchor fence first key.
Lemma YiAI(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yj entry m off=Yj s m off) ->YiAH s m anchor ->YiAH entry m anchor.
Proof.
intros Frame J Cells(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&key& (R&Ix&Fld&Links) &Log&Mark&Send&Recv&A&B).
pose proof(Ysn s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,Yci s bs tx anchor fence first k ->Yci entry bs tx anchor fence first k).
{ intros k K;refine(Ycf s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxq s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.
Lemma YiAJ input ctxt s0 k lower(d u entry fin:S)child cr m key out anchor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d(Yh guestFn_frame_start)entry ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word m ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->YiAH entry m anchor ->Yj entry m 32=panSem.Word key ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yx u=Yx fin -> (exists bs tx fence first,Yci u bs tx anchor fence first key) /\ Yj u anchor 32=Yj entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&addr&Tables&J&Floor&Sent&Addr&Sender&Key)Read Body End.
rewrite Read in Addr;injection Addr as<-.
pose proof(YiAF input ctxt s0 k lower d u entry fin child cr m sender key out bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K&Words).
split;[|exact(Words 32(or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.
Lemma YiAK(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->YiAH s m anchor ->Yj entry anchor 32=Yj s anchor 32.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&first&_&_& ((h&_&_&_&H&_&_&_&_&_&Fit&Bound&_) &_) &_).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp);unfold Yj;apply Older;rewrite Yo by lia;lia.
Qed.
End QcNV.
Module QBa.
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
Import QgW QxL QMg QdU Qb3 Qbfa QeB QlR QZ Qhg QU QcLL QFk QE8 QB0 QcLT QLA Qan QaF Qaa Qao Qkt QQ QbO QcN6 Qac Qai QcLY QAI QJ QcNV QB8 QY QN QkG Qdm QG Qad Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ywk(s:S)(msg:word 64):=exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,Ybw s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yj s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca/\ Yj s m 16=panSem.Word sender/\Ycv bs tx msg fence first s sender/\ Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Lemma YiAL(s:S)m msg:Ya s(strlit "cm")m ->Ywk s msg ->YiAH s m msg.
Proof.
intros Cm(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&sp&fp&Tables&J&Floor&Name&Addr&New&Sent&Read&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.
Lemma YiAM(s:S):Yi9B s<->exists msg,Ywk s msg.
Proof.
split.
- intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg&bs&pl&rows&n&bo&arr&tx&log&builder&I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.
Theorem YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) -> (forall a,YA msg 176 a ->memory z a=memory s a) /\ Ybw z bs pl rows n bo arr tx log builder msg fence first/\ Yci z bs tx msg fence first ca/\Ycc s z bs tx msg fence first/\ Y0X s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:Y0X s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v), (Ygfp c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (Ygfp a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi98 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi3Z input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(YoA f z bs pl rows n bo arr tx log builder msg fence first ca F Tf(Ycf e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Ycc s z bs tx msg fence first).
{ intros owns R.
apply(Ya3 f z _ _ _ _ _ F),N,(Ya3 v e _ _ _ _ _ E),Keep, (Ya3 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya3 s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C), (f_equal memory E:memory e=memory v),(MarkKeep addr C), (f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f), (Yi3n e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yy)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v), (Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
Theorem YiAO msg input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->reached Yz d Yfw z ->Ywk s msg ->Ya s(strlit "kind")(n2w 2) -> (forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->evaluate(YgJ,s)=(None,z) ->YiV s ev ->Ywk z msg/\YiV z ev/\ Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp)Kind Names I Pre Fits.
destruct(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1 I)))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
split.
2:{ split;[refine(Yi46 s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound0&_).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YA;rewrite Yo by lia;lia. }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d Yfw z _ D Root Hit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(Ycf s z _ _ _ _ _ _ All R)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact Ms.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End QBa.
Module QcNW.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QgW QxL QMg QzQ QNu QKf QJb QAB QdU Qb3 QeB QZ QT QU QkL QLI QE8 QB0 QLA QOI Qyq QbZ Qan QaF Qaa Qao Qbj QaG Qah Qvg Qni Qkt QQ QbO Qac QyU Qai QJ Qab QBa QY QnA QN QkG Qdm QG Qae Qba Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YIZ {F}(s:state 64 F)ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,YH ev/\YE s ev/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")sender/\(YcL bs sender \/Yci s bs tx msg fence first sender) /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca.
Lemma YiAP(s t:S)ev msg:YIZ s ev msg ->gas_step s t ev ->Y1j s t ->YIZ t ev msg.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Yi59 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ymg bs tx msg fence first s t sender Pass Key) (conj _(conj Floor(conj _(YTI s t bs tx msg fence first ca Pass Created))))))))).
- unfold YE;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Ysn s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Theorem YiAQ(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached Yc4 s Yio w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(v,stop) ->Yq1 v ->YH ev ->YaB s ev rec ->Y0X s a ->Ybw a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yci a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->Ywk w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YE in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ygfj a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygg9 x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi92 s w site(proj1 M)Sc Site)as ->.
assert(Keep:Ycc a site bs tx msg fence first).
{ intros owns R.
refine(Yjg a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YggD a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Ycf a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Ycf a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
Import ListNotations.
Theorem YiAR msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YIZ s ev msg ->YaB s ev rec ->reached Yc4 s Yio w ->evaluate(Yc4,s)=(v,last) ->Yq1 v ->Ywk w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(Yi96 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(YiAP s x ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YgfS x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoA x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi99 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YoA fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Ycf en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(YiAQ s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(Yfo s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi3n en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Ycf fin after _ _ _ _ _ _(Ya3 fin after _ _ _ _ _ Out) (Ycf en fin _ _ _ _ _ _ Keep R)).
Qed.
Theorem YiAS msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YIZ s ev msg ->YaB s ev rec ->reached Yc4 s Yio w ->evaluate(Yc4,s)=(Some(panSem.Return v),last) ->Ywk w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(YiAR msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run(or_introl(ex_intro _ v eq_refl))).
Qed.
  Definition YiAT {F}(d u:state 64 F)anchor:=forall(second:bool)e h ev rec w last,let handler:=Yh(if second then guestFn_op_create2 else guestFn_op_create)in reached Yz d handler e ->Yl e=Yl d ->reached handler e Yc4 h ->qbb d ev rec h ->reached Yc4 h Yio w ->evaluate(Yc4,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yl u=Yl last ->YIZ h ev anchor.
End QcNW.
Module QcNX.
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
Import QT QgW QZ QaG QJ QN Qao QcNW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiAU {F}(d u:state 64 F) (key:word 64) :=forall anchor,YiAT d u anchor ->exists bs tx fence first,Yci u bs tx anchor fence first key.
Definition YiAV {F}(d u:state 64 F) :=exists child fresh m key,YE u child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\ Yj u fresh 16=panSem.Word(n2w 2) /\Yj u child 112=panSem.Word m/\Yj u fresh 40=panSem.Word m/\Yj u m 32=panSem.Word key/\ w2n child+280<=w2n(m+n2w 32)%w/\YiAU d u key.
End QcNX.
Module QcNY.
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
Import QQ7 Qbg6 QZ Qgi QbZ QaF QcNR QcNQ QbI Qah QqA QQ QbF Qac Qai Qqr QJ Qaj QB8 QY QN QG Qld QcNO QcNS QcNT QcNX QaG QMx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Definition YiAW {F}(d u:state 64 F)(v:N):=exists en mid child cm,reached Yz d Ybm en/\ evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yx u=Yx mid/\YE u child/\ Yj u child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\ transfer_arguments en u cm/\ (forall ev rec,YE d ev ->FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->Yd9 d en ev rec/\Yj u ev 112=Yj en ev 112/\ ((v=244 \/v=250) ->YiA4 d en u/\YiAD d en ev) /\ (~(v=244 \/v=250) ->YiAA d en ev)).
  Definition YiAX {F}(d u:state 64 F)(v:N):=forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) -> (Yj u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\YiAV d u) /\ ((v=240 \/v=245) ->Yj u fresh 16=panSem.Word(n2w 2)) /\ (~(v=240 \/v=245) ->YiAW d u v).
Theorem YiAY v input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Ybm s ->nested_frames root stack((ev,rec)::tail) ->YaB s ev rec ->Yad s ev ->YiV s ev ->Yd9 d s ev rec -> (Ymy s \/YA8 s) ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yx u=Yx t ->~(v=240 \/v=245) ->YaB d ev rec -> ((v=244 \/v=250) ->Ymy s/\quiet_path d s/\YiAD d s ev) -> (~(v=244 \/v=250) ->YiAA d s ev) ->YWx start d d u ev rec tail lower/\YiAX d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(YiA9 input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Ywj input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiA8 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L& (_&_&Tag&_) & (Ptr&Top&Args) &Hold&Parent&B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _(conj _(conj Top(conj _ _)))).
- unfold YE;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E&Old&_) &_).
unfold YE in A,E;rewrite E in A;injection A as<-.
rewrite Old in R;injection R as<-;refine(conj Obs(conj _(conj _ Paid))).
{ unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q&Origin&Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold Yj;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d(proj1(path_mapped _ _ _ _ M Site))Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as<-.
unfold Yj in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End QcNY.
Module Qeb.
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
Import QLQ QbSc QaF Qcn FrameIterationWork QbU Qam QS3 QN QCO.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiAZ:list N:=YfSI++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition copy_bytes:list N:=[60;55;57;62;94;82;83].
Definition YnS:list N:=[160;161;162;163;164].
Definition YoZ:list N:=[240;241;242;244;245;250].
Definition YiAa:list N:=copy_bytes++YnS++[85;255]++YoZ.
Definition YiAb(i:N):=negb(List.existsb(N.eqb i)YiAZ).
Lemma YiAc:List.filter YiAb YfSX= [55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Lemma YiAd {F}(s y:state 64 F)j pc(op:word 8):YrS s y j ->~YbE s y j ->eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) ->w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->List.In(w2n op)YiAa.
Proof.
intros((((Ar&Ml) &_) &_) &_)NC Pc Fetch N1 N2 NK Done.
destruct Ar as[Bad|[J Na]];[contradiction|].
destruct J as[Bad|(p&b&Pos&Get&Out&N6&N7)];[contradiction|].
rewrite Pc in Pos;injection Pos as<-;rewrite Fetch in Get;injection Get as W.
assert(E:w2n op=w2n b).
{
pose proof(w2n_lt op)as X;pose proof(w2n_lt b)as Y;change(w2n op<256)in X;change(w2n b<256)in Y.
change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;exact W. }
rewrite<-E in N6,N7.
assert(Not:~List.In(w2n op)YiAZ).
{ unfold YiAZ;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter YiAb YfSX)).
{ apply List.filter_In;split;[rewrite E;exact(YgBE b Out)|].
unfold YiAb;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q&I&EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite YiAc in K.
repeat(destruct K as[H|K];[rewrite<-H;cbn;solve[repeat(first[left;reflexivity|right])]|]).
contradiction.
Qed.
End Qeb.
Module Q15.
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
Import QrA QaF QbI QQ Qbd Qkt Qao QbZ QJ Qab Qaj QT QN QG Qtp QaG Qtj Q1k QFk QdU QT5 Q0p QyU QXI Q6E QhF Qa2 QkG Qac Qai QbO QY Qqf Qgy Qah Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiAe(s mid en:S)ev:mapped s ->YE s ev ->YH ev ->evaluate(YsX,s)=(None,mid) ->Yl en=Yl mid ->Yi59 s en ev.
Proof.
intros M A Fr Run Eq.
refine(Y5N s mid en ev _(YPv mid en ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(YbP key _(YnB key)YsX _ s mid _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(YfYl s mid ev None a M A _ Run).
intros i L;apply(Yi5B ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem YiAf input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yhy7 a u ev rec 71(or_introl eq_refl)Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(YfD bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 Yz a h t ev cm target r(qbb a ev rec)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>YhE a x y ev rec)_ _ I Body Good).
- intros stmt x y o fuel Check Mx(Bw&Buf)Step Flow.
exact(conj(YOh x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow) (proj2(Ys7 stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y5N a h en ev(YPv a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFy ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YHl true en tx target).
{ destruct(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(Yi3U input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End Q15.
Module QrF.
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
Import BBCall BBCopy QdU QcM Qg1 QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qgy Qbr QaR QaI QjO QaA QJ QN QCO QG Qap Qmo Qsj.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Local Abbreviation S104:=(state 64 HostMemory.HostMemory).
Definition dispatch_ready(byte:N)(pre:S104->word 64->word 64->Prop)(start:S104)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=byte ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->pre a ev rec.
Definition YiAg(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yd2 a bs pl rows n bo arr tx log builder msg fence first/\YcD bs tx msg fence first a ev.
End QrF.
Module QP8.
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
Import QeR Qbf QgP Qjr Qat QT QU Qao QaU Qkt Qtp QS2 QdN QAF QyO QQ QWQ QRJ Qe8 Qac Qjo Qos QJ Qab Qaj QlN QN Qak QOG QZ Qaa.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Definition Yoz {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):= (YH ev/\w2n rec+104<=w2n ev) /\qbb o ev rec x/\ YgH x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\YeT x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiAh {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh q r base off:YNz ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yj t base off=Yj s base off) \/exists u last,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u base off=Yj s base off/\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yit body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yj z base off=Yj s base off).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y3P s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact Safe. }
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YXn body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YhE o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yyp s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsD(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZG s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y1L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTw _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YhE o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiAi {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yj t ev 112=Yj s ev 112) \/exists u last,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ev 112=Yj s ev 112/\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiAh body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiAj {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh es q r base off:YNz ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u base off=Yj s base off/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yit body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(YnQ 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdDp(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:Yj z base off=Yj s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(YfxC s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:Yyp s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsD(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZG s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y1L s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTw _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yfdm s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(YhE o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiAk {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ev 112=Yj s ev 112/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiAj body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiAl {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(Yp9 o x y ev rec E Ix)|split]].
- exact(YdBQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YT6 {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yl y=Yl x ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply YiAl;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.
Lemma YiAm {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh es q r base off:YNz ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yj t base off=Yj s base off) \/exists u last w,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u base off=Yj s base off/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yit body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(YiAl o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:Yj z base off=Yj s base off).
{ refine(reader_invocation body start(fun u=>Yj u base off=Yj s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YT6 o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeh _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:Yyp s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTw _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YT6 o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.
Lemma YiAn {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yj t ev 112=Yj s ev 112) \/exists u last w,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ev 112=Yj s ev 112/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiAm body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
  End QP8.
Module Q5U.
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
Import Qlg QaD Qat QZ QT QU QCV Qfb Qcq Qao Qkt Qtp QsJ QQ Qha Qbn Qeq QgS Qab Qbv Qbl QaL QYZ QN Qau QaT Qc2 QiN QxZ Qae Qa7 QcI QUg Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YiAo {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first r hp addr ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->Yj s msg 152=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yav r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Yb1 s bs tx ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb1 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(YfxQ s t o ev rec r hp addr ret Fr N(YcS s ev rec(proj1(proj1 Ix)))M Ev S168 Row Hp Lim Addr Ix Run)as Q.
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
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YK8 tab(array_order(table_arrays_at r))(Yc9(table_arrays_at r))addr hp(Yav r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YdEP en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv RMen(or_introl eq_refl)S152(Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(Ydca en fin bs pl rows n bo arr tx log builder msg fence first(Yq r)addr(n2w 1)rv RMen(YdY s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(Ycr fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(YdY fin t _ _ FrT Ifn).
Qed.
  Theorem YiAp {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first r hp addr c ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->Yj s msg 152=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yav r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->Yb1 s bs tx ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb1 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YKl Y0M panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKl Y0M panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:qbb o ev rec u/\Yam u bs pl rows n bo arr tx log builder msg fence first/\Yb1 u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(YhE o u t ev rec EndFrame G1)|split]; [exact(Ycr u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(YdY u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKl eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiAo en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr(YhE o s en ev rec eq_refl Ix) (Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152(Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(YdY s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(YhE o fin u ev rec Inner I1)|split]; [exact(Ycr fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(YdY fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End Q5U.
Module Q3a.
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
Import QeR Qjr QrA Qat QfK QZ QT QU Qoo Qcq Qaa Qao QcT Qah Qql Qgy QaU Qbm QP8 Q5U Qkt Qtp Qqf QsJ QdN QQ QbO Qfd Qac Qai QJ Qeq QgS Qbl QY QaL Qls QN QkG Qau QG QcI Qad Qab QHa QX5 QfJ QjC.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiAq {F}(s t o:state 64 F)ev rec stmt fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap(Bw&Buf)Step Flow.
exact(conj(YOh s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow) (proj2(Ys7 stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.
Lemma YiAr {F}(o s t:state 64 F)ev rec:Yl t=Yl s ->qbb o ev rec s/\Yj s ev 112=Yj o ev 112 ->qbb o ev rec t/\Yj t ev 112=Yj o ev 112.
Proof.
intros Frame(Q&Eq);split;[exact(YhE o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiAs {F}(s t o:state 64 F)ev rec stmt fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yj s ev 112=Yj o ev 112 ->qbb o ev rec t/\Yj t ev 112=Yj o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiAq s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(Y8N s ev rec Fr Gap(proj1(proj1 Q)))as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y3V stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiAt {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c:mapped s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxW,s)=(None,t) ->qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yb1 t bs tx/\locals t=locals s/\Yj t ev 112=Yj s ev 112.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiAp en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(YhE o s en ev rec eq_refl Ix) (Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(YdY s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
assert(Slot:Yj t ev 112=Yj s ev 112).
{ unfold Yj;rewrite(f_equal memory Ft:memory t=memory z).
refine(YgDw en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(YhE o z t ev rec Ft I1)|split;[exact(Ycr z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(YdY z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.
Theorem YiAu input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Ykl(panLang.Seq YxW(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true ->reached QG.entry_call start fb h ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiAi _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiAr h l1 t ev rec F1)].
destruct(YiAk _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiAr h l2 l1 ev rec F2).
destruct(YiAn _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiAr h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yel(effect_function YcP 2)Ykl=true/\ keeps_local(strlit "addr")Ykl=true/\keeps_local(strlit "c")Ykl=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiAs u3 l3 h ev rec Ykl 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiAs u3 u4 h ev rec Ykl 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YrG Ykl u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Ykl u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Ykl,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(Ykl,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
destruct(YiAt u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiAr h last l3 ev rec Ft).
pose proof(YhE h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yec en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfxR input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Kept:Yj z ev 112=Yj en ev 112).
{ refine(Y5i input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen _ _ U P Body ltac:(lia));rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YiAs u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhE h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Q3a.
Module QT1.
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
Import Qhr Qjr QbZ QaF Qao QaG QbI Qah Q3a QP8 Qkt QdN QQ QbO Qbd Qe8 Qac Qji Qai QJ QY QN Q1k QJV QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YTo(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,YgH a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak/\ YeT a bs pl rows n bo arr tx log builder msg fence first.
Lemma YiAv(a:S)ev rec bs pl rows n bo arr tx log builder msg fence first:YmJ bs pl rows n bo arr tx log builder msg fence first a ->YaB a ev rec ->Yme a ->YTo a ev rec.
Proof.
intros(e&r&aa&ak&_&_&_&L)St Core.
pose proof L as((E&R&_) &T&_).
pose proof St as((A&B&_) &_).
unfold YE in E,A;rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.
Theorem YiAw input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YTo a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YB2)by(destruct Which as[->| ->];cbn;tauto).
refine(Yhy7 a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YT6 h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(YiAu input ctxt s0 k _ YCb h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia))).
- exact(proj1(YiAu input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QT1.
Module QcNZ.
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
Import QeR Qjr Qat QfK QT QU Qoo Qan Qaa QcT Qah Qql Qgy QaU Qbm Q3a QP8 Qkt Qtp Q1l QdN QQ QbO Qa9 Qfd Qac Qai QJ Qeq QgS QY QN QkG QG Qad QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Theorem YiAx input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true ->Yel(effect_function YcP 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yal bs tx ->reached QG.entry_call start fb h ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiAi _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiAr h l1 t ev rec F1)].
destruct(YiAk _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiAr h l2 l1 ev rec F2).
destruct(YiAn _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiAr h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiAs u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiAs u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
destruct(YiAt u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiAr h last l3 ev rec Ft).
pose proof(YhE h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yec en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi34 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (YdY u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz&Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiAs u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhE h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End QcNZ.
Module QcNa.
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
Import QbZ QWe QaF Qao QbI Qah QyX QbF0 QT1 QP8 Qkt QcNZ QQ QbO Qbd Qac Qai QJ QY QN Q1k QJV QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiAy input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 59)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YTo a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 YB2)by(cbn;tauto).
refine(Yhy7 a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YT6 h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj1(YiAx input ctxt s0 k _ YBa size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QcNa.
Module QnO.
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
Import Qhr QbSE Qg8 BBCopy QcM Qg1 QaF Qcn FrameIterationWork Qa5 QbU Qam QaJ Qcs QT1 QtX Qbr QaR QaI QjO Qji QaA QJ Qeq QN QCO QG Qap Qmo QrF Qq3.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiAz(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->Yme(dec_clock x).
Lemma YiB0 start lower:YiAz start lower ->Yi7n start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Eop))).
Qed.
Lemma YiB1 start lower byte:Ym4 start lower ->YiAz start lower -> (byte=49 \/byte=63) ->dispatch_ready byte YTo start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiAv a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yw0(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl) (YdY(dec_clock x)a _ _ eq_refl I)))).
Qed.
End QnO.
Module QfO.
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
Import Qhr QbSE Qg8 BBCopy QcM Qg1 QaF Qcn FrameIterationWork Qa5 QbU Qam QaJ Qcs QT1 QtX Qbr QaR QaI QjO Qji QaA QJ Qeq QN QCO QG Qap Qmo QrF QnO.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YTQ(extra:list N)(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->Yme(dec_clock x).
Lemma YiB2 extra start lower:YTQ extra start lower ->YiAz start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror Eop)).
Qed.
Lemma YiB3 extra start lower byte:Ym4 start lower ->YTQ extra start lower ->List.In byte extra ->dispatch_ready byte YTo start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiAv a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yw0(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl) (YdY(dec_clock x)a _ _ eq_refl I)))).
Qed.
End QfO.
Module QcNb.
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
Import QjC Qhr QeR Qjr QbYO QLn QbYN QOG QbI0 QbYR Qat QfK QZ QT QU Qoo Qfb QbZ Qan Qcq QaF Qaa Qao QaG QcT QbI Qah Qql Qgy QaU QfJ Qbm Q3a QP8 Qkt Qtp QsJ QdN QQ QbO Qfd Qac Qji Qai QJ Qeq QgS Qab QSI QTt Qbl QY QaL QN QkG Qau QJV QG QaT QbA Qad QbI5 Q1l QWe QtX QxN Qay QyX Qa9 Qbal.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiB4 {F}(o s t:state 64 F)ev rec msg:Yl t=Yl s ->qbb o ev rec s/\Yj s msg 32=Yj o msg 32 ->qbb o ev rec t/\Yj t msg 32=Yj o msg 32.
Proof.
intros Frame(Q&Eq);split;[exact(YhE o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiB5 {F}(s t o:state 64 F)ev rec stmt fuel r msg:w2n(msg+n2w 32)%w+8<=scratchStart ->Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yj s msg 32=Yj o msg 32 ->qbb o ev rec t/\Yj t msg 32=Yj o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiAq s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(YWl s ev rec _ Fr Gap(proj1(proj1 Q))Low)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y3V stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiB6 {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c ck:mapped s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YB5 ck,s)=(None,t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yf5 t tx(YD bs) /\YfV s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct N as(Fr&_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
split.
{ apply(YjB z t _ _ Ft).
refine(YfeM en z ev bs pl rows n bo arr tx log builder msg fence first _ a(ev+n2w 240)%w c rv Fr(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2 LF))) (YjB s en _ _ eq_refl(proj1(proj2(proj1 LH))))M Act S168 S152 eq_refl eq_refl Body). }
destruct(YgPo s t en z _ _ eq_refl Ft(YgPq en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgP s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybo _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yq item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgPZ s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
Theorem YiB7 input ctxt s0 k fb T chg(ext:bool)h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->Yal bs tx ->reached QG.entry_call start fb h ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n YG<=w2n bs ->qbb h ev rec t/\Yj t msg 32=Yj h msg 32.
Proof.
intros D start Shape Ct(Cc&Ka&Kc)Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhyP h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:YNz ev(msg+n2w 32)%w).
{ pose proof(proj1(proj1 Bh))as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
split;[intro Same;rewrite Same,Yo in Below by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiAh _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiB4 h l1 t ev rec msg F1)].
destruct(YiAj _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiB4 h l2 l1 ev rec msg F2).
destruct(YiAm _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiB4 h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiB5 u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiB5 u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
destruct(YiAt u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
destruct(YiB6 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache&Slot5&_).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiB4 h last l3 ev rec msg Ft).
pose proof(YhE h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yec en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Visit.
pose proof(YdY u5 en _ _ eq_refl Idx5)as Reads.
pose proof(Yi35 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D Visit U P ltac:(lia)Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(YgUN input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D Visit U P ltac:(lia)Sponge RmEn(YjB u5 en _ _ eq_refl Cache)Reads Order Kaddr ltac:(rewrite Off;change(w2n Yy)with scratchStart;lia)ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiB5 u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhE h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(YfxR input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(YgPh input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(YiB5 u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhE h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
Theorem YiB8 input ctxt s0 k lower(a u:S)ev rec op bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YmJ bs pl rows n bo arr tx log builder msg fence first a ->Yme a ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YE in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhyP a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YB2)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(YWl a ev rec _ Fr Gap St Below)as(_&Hand&_).
pose proof(YcS a ev rec St)as Floor0.
refine(YXh Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YT6 h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t msg 32=Yj h msg 32).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:Yel(effect_function YcP 2)Ykl=true/\ keeps_local(strlit "addr")Ykl=true/\keeps_local(strlit "c")Ykl=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(YiB7 input ctxt s0 k _ YCb Ykl false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- exact(YiB7 input ctxt s0 k _ hash_tail Ykl false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiB7 input ctxt s0 k _ size_tail YBa true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct(conj Cc(conj Ka Kc))Order Site Bh U P Body Good ltac:(lia)Sponge). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
refine(YY5 t ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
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
Import Ast HostMemory.
Import QfK QT QmF Qao Qbm Q3a Qkt Qtp QQ QJ QN QZ Qaa QcNb QOG Qab QeR Qfd.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
  Definition YiB9(ev msg ptr:word 64)off:= (ptr=ev/\off=112) \/ (ptr=msg/\off=32/\w2n(msg+n2w 32)%w+8<=scratchStart).
Lemma YiBA ev msg ptr off:YH ev ->YiB9 ev msg ptr off ->YNz ev(ptr+n2w off)%w.
Proof.
intros(Floor&Top&_)Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> &Low)].
- split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma YiBB {F}(o s t:state 64 F)ev rec ptr off:Yl t=Yl s ->qbb o ev rec s/\Yj s ptr off=Yj o ptr off ->qbb o ev rec t/\Yj t ptr off=Yj o ptr off.
Proof.
intros Frame(Q&Eq);split;[exact(YhE o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBC {F}(s t o:state 64 F)ev rec stmt fuel r msg ptr off:YiB9 ev msg ptr off ->Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yj s ptr off=Yj o ptr off ->qbb o ev rec t/\Yj t ptr off=Yj o ptr off.
Proof.
intros[(-> & ->)|(-> & -> &Low)].
- exact(YiAs s t o ev rec stmt fuel r).
- exact(YiB5 s t o ev rec stmt fuel r msg Low).
Qed.
End QcNc.
Module QcNd.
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
Import QeR Qbf Qjr QbI6 Qat QU QaU QP8 Qkt Qtp QS2 QAF QQ QRJ Qe8 Qac Qos QJ Qab Qaj QN QOG QZ Qao QcNc.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBD {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh q r ptr ofs:YiB9 ev msg ptr ofs ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yj t ptr ofs=Yj s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ptr ofs=Yj s ptr ofs/\locals u=locals s|+ (key,w) /\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yit body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yj z ptr ofs=Yj s ptr ofs).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y3P s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(YiBA ev msg ptr ofs Fr Watch). }
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YXn body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YhE o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yyp s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsD(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZG s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y1L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YTw _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(YhE o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBE {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh f es q r ptr ofs:YiB9 ev msg ptr ofs ->arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yj t ptr ofs=Yj s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ptr ofs=Yj s ptr ofs/\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(Yit body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=fun y:state 64 F=>Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b y/\Yj y ptr ofs=Yj s ptr ofs).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx(B&P);split;[exact(YiAl o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold Yj;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs eq_refl)Entry Body Fl0)as(Qz&Slot).
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
- right;exists(set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YT6 o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(YhE o z t ev rec Ft(proj1(proj2 Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.
Theorem YiBF {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b ptr ofs:YiB9 ev msg ptr ofs ->mapped h ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r -> (qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(YiBA ev msg ptr ofs(proj1(proj1 Bh))Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[Done|(u&last&c&A&M&I&Ptr&D&C&E&Eq)].
- left;exact(YiBB h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YiBD _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)as[Done|(u1&l1&v1&S1&M1&B1&P1&L1&R1&F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(YiAj _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&P2&A2&_&R2&F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(YiBD _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)as[Done|(u3&l3&v3&S3&M3&B3&P3&L3&R3&F3)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(YiBD _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)as[Done|(u4&l4&v4&S4&M4&B4&P4&L4&R4&F4)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(YiBD _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)as[Done|(u5&l5&v5&S5&M5&B5&P5&L5&R5&F5)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YiBE _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)as[Done|(u6&l6&v6&S6&M6&B6&P6&L6&R6&F6)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YiBE _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)as[Done|(u7&l7&v7&S7&M7&B7&P7&L7&R7&F7)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YiBE _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)as[Done|(u8&l8&v8&S8&M8&B8&P8&L8&R8&F8)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(YiAm _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)as[Done|(u9&l9&v9&S9&M9&B9&P9&L9&R9&F9)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YiBE _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)as[Done|(u10&l10&v10&S10&M10&B10&P10&L10&R10&F10)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P9))|].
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
Import QbI0 Qat QZ QT Qp0 QU Qcq Qaa QbI QP8 Q5U Qtp QdN QyO QQ Qeq QgS Qaj Qbl Qls QN QkG Qau QcI Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiBG {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c ck:Y7 s ->mapped s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YB5 ck,s)=(None,t) ->locals t=locals s/\Y7 t/\(forall i,i<280 ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev) /\exists aa ak,Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Setup:Yga s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yfo s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YiAp en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(YhE o s en ev rec eq_refl Ix) (Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(YdY s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(YhE o z t ev rec Ft I1)as Jt.
pose proof(YoT s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yfe9 en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(YoT z t ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yhw z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QcNe.
Module QcNf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QYV QbI0 Qat QfK QZ QU Qaw QcT Qah Qql QaU Qbm QP8 Qkt QcNd QcNe QdN QQ QbO Qfd Qac Qai QJ Qab Qbl QY QN QG Qas QcNc QcNb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiBH input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b ptr ofs:YiB9 ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t -> (qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Y7 u/\ Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u/\ Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YiBF h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)as[Done|(u3&l3&c&S3&M3&B3&Ptr3&A3&C3&R3&F3)];[left;exact Done|].
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;exact(YiBB h l3 t ev rec ptr ofs F3(YiBC u3 l3 h ev rec Yfj 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(YiBC u3 u4 h ev rec Yfj 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4&Ptr4).
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YiBG u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:Yj u5 ptr ofs=Yj u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(YiB6 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End QcNf.
Module QcNg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZ QiP Qaa QbI QzK QP8 Qqf QdI QkD QQ Qir QJ QN Qds QG Qas QcNc.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiBI {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:YiB9 ev msg ptr ofs ->let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b t/\ Yad t ev/\Y7 t/\Yj t ptr ofs=Yj x ptr ofs.
Proof.
intros Watch site Cs Root M(N& (Xx&Bf0) & (_&Links) &Handles)Bf Ba Enter Body.
destruct N as(Fe&Gap);pose proof(conj Fe Gap)as N.
destruct(YGx start x t o site ev rec args Ydb ls rt _ Cs Root(conj eq_refl eq_refl)M Fe Gap(conj Xx(conj Bf Ba))Enter Body Logic.I)as(Xt&Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> &Below)];[|exact(Low _ Below)].
unfold Yj;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(YUa x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YzE x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yj;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcNg.
Module QcNh.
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
Import QjC QxN Qjr Qat QT QU QbI2 QbI3 Qan Qah Qgy Qkt Qtp QtX QQ QbO Qa9 Qbd Qac Qai QJ Qeq QgS QY QajZ QaL QN QkG QG Qay Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YiBJ input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Gap Ix RM C Idx Order Addr High Fit Run addr Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YhE o ex en ev rec eq_refl Ix)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y5i input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(YfeI input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydbd en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QcNh.
Module QcNi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QYV QbT1 Qat QZ QT QU Qoo QiP Qan Qaa Qah QaU QP8 Qkt QcNf QcNg Qtp QcNh Q1l QQ QbO Qa9 Qac Qai QJ Qab Qaj Qbl QY QN QG QdY Qak Qas Qad QcNc Qbal.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiBK input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b ptr ofs:YiB9 ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->Yal bs tx ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/YAU fb h ev(strlit "warm_after_charge") /\YAU fb h ev(strlit "ext_code_of") /\ (exists u last,reached fb h YAw u/\mapped u/\qbb h ev rec u/\Yj u ptr ofs=Yj h ptr ofs/\ evaluate(YAw,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N&_).
destruct N as(Fr&Gap).
destruct(YiBH input ctxt s0 k Yun h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch D Root Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Ba&Bx&Ptrx&Addr&Rx&F)].
{ left;exact Done. }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(YiBI start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By&Bfy&Bay&Ptry).
pose proof(YT6 h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YT6 h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&Ien&_& (RMen&Cache&Idx) &_).
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(reached_trans _ _ _ _ _ _ Root In)as HitCode.
destruct(Yi34 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz&Upper).
assert(Ptrz:Yj z ptr ofs=Yj en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)];[exact Upper|].
exact(proj1(YgUN input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(YiBJ input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply Cells.
rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:Yj u5 ptr ofs=Yj h ptr ofs).
{ unfold Yj;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next) (conj(YhE h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
Qed.
End QcNi.
Module QcNj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QYV Q8K QqN QfK QT QmF Qao QbI QbO4 QaU Qbm Qkt Qtp QQ Qac Qaq QJ QbD Qaj QN QkG Qak QZ Qaa QcNc.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiBL {F}(x z h:state 64 F)ev rec args p ls rt r msg ptr ofs:YiB9 ev msg ptr ofs ->panSem.code x=Yi ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec z/\Yj z ptr ofs=Yj x ptr ofs.
Proof.
intros Watch Cy Fr Gap(Bank&Buf)Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1 Bank))as(sp&Top&_&Bound).
destruct(proj1(proj1 Bank))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
split.
2:{ unfold Yj;apply W;destruct Watch as[(-> & ->)|(-> & -> &Low)];[right|left;lia].
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YDn h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.
Lemma YiBM {F}(x z h:state 64 F)ev rec r msg ptr ofs:YiB9 ev msg ptr ofs ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->Yj x ptr ofs=Yj h ptr ofs -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->qbb h ev rec z/\Yj z ptr ofs=Yj h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y/\Yj y ptr ofs=Yj h ptr ofs).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)by(intros s t E _ _(H&Ptr);split;[exact(Yp9 h s t ev rec E H)|unfold Yj;rewrite(f_equal(@fst _ _)E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Ptr)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YiBL u y h ev rec args p ls rt o msg ptr ofs Watch(proj1(path_mapped _ _ _ _ M At))Fr Gap I(Span site args u At Here(proj2 I))Entry Body Flow)as(Q&Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)(conj B Ptr0)E Lf).
- destruct(Guard _ _(reached_root _ _)(conj B Ptr0)E Logic.I)as(Q&Ptr).
exact(YiBC y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr Gap Q R Lf Ptr).
Qed.
End QcNj.
Module QcNk.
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
Import BBCopy QbT6 QbT7 QbZ QaF Qao QbI Qah QyX QbF0 QT1 QP8 Qkt QcNi QcNj QQ QbO Qbd Qac Qai QJ QY QN Q1k QJV QG.
Import QT QZ QaU QTt QX5 Qfb Qab Qd3 Qan QcNc Qhr Qji QSI QdN Qe8 QaG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiBN input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yem a ->YgH a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->YeT a bs pl rows n bo arr tx log builder msg fence first ->YiB9 ev msg ptr ofs ->qbb a ev rec u/\Yj u ptr ofs=Yj a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 YB2)by(cbn;tauto).
assert(Handler:forall h t r,reached Yz a(Yh(YuK 60))h ->Yl h=Yl a ->evaluate(Yh(YuK 60),h)=(r,t) ->Yah r ->qbb a ev rec t/\Yj t ptr ofs=Yj a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YT6 h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(YiBK input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm&Code&x&last&Visit&Mx&Ix&Ptr&Tail&Frame)].
- exact Done.
- apply(YiBB h last t ev rec ptr ofs Frame).
destruct(YiBM x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr(Y9l a ev rec M Fr Gap St Pb Ready h E(YgDS h ev(proj1 Mh)Warm Code)x Visit)Tail Good)as(Q&Slot);exact(conj Q Slot). }
destruct Final as(((Stack&Obs) &Buf) &Slot);split.
2:{ unfold Yj;rewrite<-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(Yhy7 a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:Ye3 ev rec(ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> &Lo)].
- exact(proj1(proj2(Y8N a ev rec Fr Gap St))).
- exact(proj1(proj2(YWl a ev rec _ Fr Gap St Lo))). }
refine(YXh Yz a a u ev rec 60 _ Byte(reached_root _ _)Fetch M Fr Gap(YcS a ev rec St)Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack&Obs) &Buf) &Slot).
unfold Yj in Slot;rewrite<-Slot.
destruct Watch as[(-> & ->)|(-> & -> &Lo)].
+exact(proj2(proj2(Y8N t ev rec Fr Gap Stack))).
+exact(YY5 t ev rec _ _ Lo Stack eq_refl).
Qed.
Theorem YiBO input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yem a ->YTo a ev rec ->qbb a ev rec u/\Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
exact(YiBN input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112 D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_introl(conj eq_refl eq_refl))).
Qed.
Theorem YiBP input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->Yem a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YmJ bs pl rows n bo arr tx log builder msg fence first a ->Yme a ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YE in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhyP a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
exact(proj2(YiBN input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32 D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.
Theorem YiBQ input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yem a ->YTo a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(YiBO input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNl.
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
Import Qg1 QJ QN Qmo.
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
Import Qg1 QJ QN Qmo.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNo.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNp.
Module QcNq.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNq.
Module QgO.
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
Import Qeb BBCall QbSA BBCopy QqZ QcM Qg1 QbS4 QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaI QjO QaA QCO QG Qap Qmo Qas.
Import QN QJ QbOb Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiBR(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)(copy_bytes++YnS) ->~Yem(dec_clock x) ->YbX start y.
Definition YiBS(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=Yem s ->exists l,YNS(Yl s)ev rec l.
End QgO.
Module QcNr.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI Qmo.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNr.
Module QcNs.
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
Import BBCall BBCopy Qg1 FrameIterationWork Qa5 Qbr QaR QaI Qmo.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNs.
Module QcNt.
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
Import Qg1 QJ QN Qmo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNt.
Module QrG.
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
Import Qeb BBCall QbSA BBCopy QqZ QcM Qg1 QbS4 QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaI QjO QaA QCO QG Qap Qmo Qas.
Import QN QJ Qab QbZ Qao QcNY.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbI QqA QbR QbF Qkt.
Definition YiBT(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)YoZ ->forall ev rec tail root stack,YaI x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YWx start a a u ev rec tail lower/\YiAX a u(w2n op).
End QrG.
Module QcNu.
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
Import QqZ Qg1 QJ QN QG Qmo QcMA QT Qab QaF QbS4 QcNY.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qqe QaI Qbr QaR Qa5 FrameIterationWork QcM QaA Qap QbU QCO Qcn BBCopy Qam QjO QbZ Qao.
Import ListNotations.
Import Q3j QLX.
Import QcMB.
Import BBCall QbSA BBCopy QqZ QcM Qg1 QbS4 Qsd QaF Qcn FrameIterationWork Qa5 QbU Qam QcJn Qbr QaR QaI QjO QaA QCO QG Qap Qmo Qas.
Import QN QJ Qab QbZ Qao QcK8 QbI QqA QbR QbF Qkt QcNR QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiBU(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->forall ev rec tail root stack,YaI x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YWx start a a u ev rec tail lower/\YiAX a u(w2n op).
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
Import Qbf QgP Qblw QbwZ QOi QBu QZ QT Qqn Qcq Qaa Qao Qcd QsP Qqf QAF QQ QjG QfH Qfd Qac QFL Qaq QbD Qaj Qbv QlN QlC QB8 QN Qak Qa6.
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
Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.
Theorem YiBV(e:state 64 F)stmt bnd extra special suffix:Yjs special(effect_function bnd 5)suffix=true -> (forall f,bnd f=true ->Ytc f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydx Yic f=true \/extra f=true) ->YN site f args ->YcQ stmt e Inv site f args) -> (forall q,special q=true ->Ynx q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yea stmt e Inv q) ->Yea stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(Y1e x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBq _ e Inv T0 _(YpQ _ _ Inv T0 bnd _ M 5)M special _ _ Check).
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
unfold Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(Y1e x z ev Fits);intros i I;unfold Yj.
apply(YeQW x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
subst f;split.
*exact(YkR _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywg _ e ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(Ygu6 x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
*exact(YkR _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywg _ e ev rec M Fr site _ args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(Y1e x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Ynx q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(Yfwk x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(YhEt ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj1 Ix))))Body Fl Fits).
Qed.
Theorem YiBW(e y:state 64 F)stmt bnd extra special: (exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\ Yjs special(effect_function bnd 5)suffix=true) -> (forall f,bnd f=true ->Ytc f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydx Yic f=true \/extra f=true) ->YN site f args ->YcQ stmt e Inv site f args) -> (forall q,special q=true ->Ynx q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yea stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj1 Seed))as St.
refine(Ygu7 e y key sh es tail ev rec Entry M Fr St entry_transfer _(YiBV e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(YkR _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywg _ e ev rec M Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
Theorem YiBX(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,Ydx Yic f=true ->YN site f args ->YcQ(Ydz(Yh f0))e Inv site f args) ->Entry e ->evaluate(Ydz(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YiBW e y _ Ytc(fun _=>false)Ynx _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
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
Import HostMemory.
Import Qblw Qbwa QbDx QrA QZ QT QU QkW QbS4 QbS3 QlQ QbZ QaF Qao Qcd QbI QGa QbDy Qkt Qqf QcNv QaN QQ QjG Qbd Qac Qqr QbF5 Qaq QJ QbD Qab Qaj QlC QB8 QgM QY QN QG QdY Qas QcNT QcNO.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiBY(start e t:S)f0 ev rec ret: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args) -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(fun x=>rjbL e ev rec x/\YiV x ev)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymy en/\ rjbL e ev rec en/\YiV en ev/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\ (flag<>ValWord(n2w 1) ->YdL e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfQX op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit:rjbL e ev rec pre/\YiV pre ev).
{ refine(YiBX e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YGx start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhEy start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
destruct Fit as(Ipre&Fpre).
assert(Fen:YiV en ev).
{ apply(Y1e pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdL e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdL e post ev rec).
{ apply(Ysc e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(YOh post fin e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:Yjj post ev rec).
{ apply(Ytn mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(Ys7 QGa.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)by(unfold Yx;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(Ysc e fin t ev rec Et Ifin)|exact(proj2(Ytn fin t ev rec Et Bfin))].
Qed.
Definition YiBZ {F}(s z:state 64 F)ev rec:=exists en mid,reached Yz s(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Ymy en/\quiet_path s en/\YiAD s en ev/\qbb s ev rec en/\YiV en ev/\Yx z=Yx mid.
Theorem YiBa(start s t:S)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY s(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args) -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY s(n2w op)) -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(fun x=>rjbL e ev rec x/\YiV x ev)site f args)) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,YiBZ s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(Yix Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
apply(Yg9B s t ev rec(n2w op)(fun z=>YiBZ s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(Yg9C op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(YaY s(n2w op)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yeqp _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiBY start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&Fits&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(YiAE op _ s h t' en ev value Op Fb Mh Fe(proj1(proj1 Sx))MGh HRun Inner). }
split.
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfX1 _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfwr start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcNw.
