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
Module QcMF.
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
Import Qbc QgS QuQ QKN Qbtw Qcx QNz QBj QT QqB QkX Qcl Qaa Qao Qb9 Qbo QVd QDc Qbn QsY Qqh QAe QQ Qjy QfP Qbd Qff Qac Qbe5 Qaq QJ QbD Qaj Qbu QlW QN Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbO1.
Import ListNotations.
Definition Yi7Y op:=before_mark Yr3(YeI op).
Definition Yi7Z f:=YgRt f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma Yi7a op:op=241 \/op=242 ->Yjp Yni(effect_function Yi7Z 5)(Yi7Y op)=true/\ checked_sequence_spine Yr3 YhAY(YeI op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem Yi7b {F} op(e y o:state 64 F)ev rec r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(YeI op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(Yi7Y op,e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(Yi7a op Op))as Check.
refine(YBB _ e Q T _(Yp0 _ _ Q T Yi7Z _ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root(YeI op)e)At Here)as(q0&R0&Call0).
unfold Yi7Z,YgRt in B;repeat rewrite andb_true_iff in B;destruct B as((B&Ng) &Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YFk,cc_bnd,YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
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
exact(YfxU _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfxF x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma Yi7c {F} op(e x o:state 64 F)ev rec site: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(YeI op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->reached(YeI op)e site x ->Yr3 site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(YfM _ _ _ _ _(sequence_spine_path Yr3 YhAY expansion_closed _(proj2(Yi7a op Op))e x site(proj1 M)At Mk))as(y&Run&Same).
exact(rjbL_data o y x ev rec(eq_sym Same)(Yi7b op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End QcMF.
Module QcMG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qav Qao Qgo Qbp QbH QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qbk Qac Qab QcL9 Qak QCI Qbd4.
Import QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QbS6 QkX.
Import QcLD Qqh QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import QuQ QyV Qfo QUF.
Import QcLo QKN.
Import QIL QXn QY4 Qbtw Qcx Q4l Qws QaY.
Import QcMD QTX.
Import QiH QhK Qzn QcME.
Example sender_skip_expansion:excludes_site sender_site YgRr(discard "extend_memory"[Y4t])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi7d op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yi ->reached QG.entry_call start(Yh(Yax op))e -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeI op)e(Yi7U op)m ->rjbL o ev rec m ->Yi5b m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi7U op)m site x ->sender_site site=true ->Yd7 x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi7U in Tail,At.
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(YfB _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaU _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Ydi m u None(strlit "extend_memory")[Y4t]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "extend_memory")[Y4t]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPu m q _ _ _ ls rt Hq Enter))as Hit.
destruct(YsH start en C Hit)as(amount&Arg&Small).
destruct(Yqp en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&_&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Py:Yi5b y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(YFM ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(Yi5c ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(Yi7W op Op)as(_&_&Spine&_&Check).
destruct(YfM _ _ _ _ _(Q4l.binding_spine_path sender_site YgRr sender_closed _ Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YI _ _ _ _ E Mm)as Mu.
destruct(Yi7X ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad)Run)as(_&It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yi1 t x _ _ _ _ _ _ _ _ _ _ _ _ It(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QTX.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMG.
Module QYf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qav Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qab QcL9 QCI Qbd4.
Import QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QbS6.
Import QcLD QbM.
Import QcLm Qpx QJo QbS5 ReachKey Q0h.
Import QuQ QUF.
Import QcLo QVy.
Import QIL QXn QY4 Qbtw Q4l.
Import QcMD.
Import QcME QP4 QcMG QcMC QcM8.
Example cc_no_alive:excludes_site alive_call YXU(YeI 242)=true.
Proof. vm_compute;reflexivity. Qed.
End QYf.
Module QcMH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU Qao Qgo QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac Qab QcL9 QCI Qbd4.
Import Qad QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QbS6.
Import QcLD QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import QuQ QUF.
Import QcLo QKN.
Import QIL QXn QY4 Qbtw Q4l.
Import QcMD.
Import QcME QP4 QcMG QcMC QcM8 QYf Qbc3 Qbc2 Q3q QZ QbON QaG Qyl QR0 Qb9o QjI Q3H.
Definition Yi7e(op:N)(h x:S)ev(bs:word 64)tx:=exists pm addr,Yl h ev 112=panSem.Word pm/\ (if op=?241 then Yl x pm 32=panSem.Word addr else YfyV ev(pm+n2w 32)%w/\Yl h pm 32=panSem.Word addr) /\ (w2n addr+20<=w2n bs \/ (w2n Yy<=w2n addr/\w2n addr+20<=dimword 64) \/Ydae true x tx addr).
Lemma sender_runtime op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeI op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Yi7e op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Cell&Key).
pose proof(binding_spine_path sender_site YgRr sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgXq h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeI op)=Some args).
{ rewrite(YgXw _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVv]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVv in Av;cbn[eval]in Av;rewrite(Ybg _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
change(Yl x pm 32=panSem.Word addr)in Cell;unfold Yl in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
change(YfyV ev(pm+n2w 32)%w/\Yl h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe&Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yddc x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTs x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QcMH.
Module QcMI.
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
Import QaC QaD Qlz QbWk QZ QT Q8d Qp6 QU QCb Q0w Q52 Qcl Qaa Qao QQ Qg7 QF6 QYK QxL Q3X Qbm Qad8 Qab Qaj QAs Qbu Qadw Qbk Qbi QZt QaQ QN Qat Qau QaT Qc2 QiF Qx7 Qae Qak Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y0I(s t:S)ev bs tx msg fence first:=Ymq s t ev msg/\Yfm s t bs tx msg fence first.
Lemma YIH(s t u:S)ev bs tx msg fence first:Y0I s t ev bs tx msg fence first ->Y0I t u ev bs tx msg fence first ->Y0I s u ev bs tx msg fence first.
Proof.
intros(C&R)(D&T);exact(conj(Yq4 s t u ev msg C D)(YqA s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame(s t:S)ev bs tx msg fence first:Yj t=Yj s ->Y0I s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold Yl|intros a H];now rewrite(f_equal(@memory _ _)E:memory t=memory s).
- intros owns R;exists owns;split;[exact(YhO s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem Yi7f(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yx5 s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y0I s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yq a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybt).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdEm s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdBR s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdEo s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YC;lia].
apply(proj1(YfK(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcI s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yrm s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf3l s t bs pl rows n bo arr tx log builder msg fence first O warm_fields(Build_record_table 152 20 24 4)a hp key value ret RO BsR TxR MsgR(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(_&_&_&_&_&_&_&Post&_).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem Yi7g(s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Ygh s child rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yx5 s(Y8(memory s)child 168)addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Y0I s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycn s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybt s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygh en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Yo0 s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yl en msg 152=Word tab)by(change(Yl s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybt).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
refine(YIH s en t child bs tx msg fence first(pass_frame s en child bs tx msg fence first eq_refl)_).
refine(YIH en fin t child bs tx msg fence first _(pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(Yi7f en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M(Yo0 s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Rel eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yi7h(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->Yx5 s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Y0I s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y9o s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
refine(YIH s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YIH en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
exact(Yi7g en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Yo0 s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Addr Key Run).
Qed.
Theorem Yi7i(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdFI s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YVj,s)=(None,t) ->Y0I s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFK s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
apply(YIH s mid t ev bs tx msg fence first).
{ destruct(Ydi s mid None _ _ C)as(pc&ls&rt&rv&z&Enter&Body&Frame&_).
destruct Live as(_&_& (Ev&_) &_&a&b&RM&_).
exact(YC4 s mid ev bs pl rows n bo arr tx log builder msg fence first RM(Y4b s z mid ev(Yi5k ev Fr s z _ _ pc ls rt rv(or_introl eq_refl)M Ev Enter Body) (YOM z mid ev(f_equal(@Yx _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(Yi7h mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QcMI.
Module QcMJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QuQ Qbd6 Qbd4 Qcx Q4l QIc QZ QT Qp6 QU Qaa Qao Qb9 QzK QbA QTX QQ QaMh Q0h QF6 QbFc Qac QcMI QxL QbFd Qaf QJ Qab Qaj Qbk QN Qadk QCI Qak Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi7j(s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Yk3 s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdFO name,s)=(None,t) ->Y0I s t ev bs tx msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdFP s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y9o s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(Yo0 s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(YIH s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YIH en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
refine(Yi7g en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp&fp&top& (Hp&_) &_) &_).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi7k(u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->Yk3 u ev rec root bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Y0I u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y94 \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y94,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:Yft body en addr).
{ destruct B as[->| ->].
- apply(YdEI en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YCY(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 Mu)Ev(Yz6[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YhE body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdEJ en t body r B(proj1 Mu)Run)as G.
apply(YC4 u t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(Yi5i ev Fr addr i Range);cbn in In;intuition lia.
Qed.
Lemma Yi7l(x y:S)ev bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Y0I x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold Yl|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(Yi5h x y bs tx msg fence first owns R D B).
+intros;now rewrite(f_equal snd E:globals y=globals x).
+intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem Yi7m op(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Yk3 x ev rec root bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s(Yhu op)(ev+n2w 240)%w ->evaluate(Ygak op,s)=(None,t) ->Y0I s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x/\Y0I s x ev bs tx msg fence first).
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x y E(Jx&H);split;[exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Jx)|exact(YIH s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(Ygal op Op)as(_&Checked&Keeps).
refine(YdF0(Ygak op)s P(Yhu op)(ev+n2w 240)%w Same(YfZf op)YfZg _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl))Word Run).
- intros q Q x y At(Px&W)Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(YdD _(Yb3 5)q Read x y None(YJ _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YIH s x y ev bs tx msg fence first W(Yi7l x y ev bs tx msg fence first Data D B))].
+assert(Orig:q=YdFO(Yhu op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(YfZd x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E)|exact(YIH s x y ev bs tx msg fence first W(Yi7j x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At(Px&W)Key Enter E.
unfold YfZg in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YIH s x y ev bs tx msg fence first W(Yi7l x y ev bs tx msg fence first Data D B))].
+apply bool_decide_spec in Charge;split;[|exact(YIH s x y ev bs tx msg fence first W(Yi7k x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_introl Charge)Px Enter E))];eapply YddT;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;split;[|exact(YIH s x y ev bs tx msg fence first W(Yi7k x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_intror Cost)Px Enter E))];eapply YddT;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Yi7n op(s x:S)goal ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yk3 s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->reached(YMB op)s goal x ->price_site goal=true ->Y0I s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(Ygal op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfM _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(Yi7m op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YIH s t x ev bs tx msg fence first Jt);apply(Yi7l t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QTX.reached_byte_order _ _ _ _ At)].
Qed.
End QcMJ.
Module QcMK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd7 QuQ Qbd6 Qbd3 Qbd5 QyV QT Qp6 QU QkX Q0w QDd Qbe QJo Qav Qan Qaa Qao QzK Qfo QaJ Qgo Qbp QLK QcLB QsF QEa QQ Qa9 Qac QY4 QcLo Qai Q3X Q8h QbFd Q8R Qaq QJ Qab Qaj QN QG QCI Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition scratch_below(s:S)(rec:word 64):=exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.
Lemma Yi7o(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_& (fp&sp&_&G&_&H) &_);exists sp;auto.
Qed.
Lemma Yi7p op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 mid bs pl rows n bo arr tx log builder msg fence first ->YdFI mid ev val ->Ydcq mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5W bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YVj,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygab _ _ _ _(proj1(proj2(Ygaj op Op)))Mu R Mark)as(-> & ->).
destruct(Ydd2 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Yo0 mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (Yi1 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (Ydcr mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YXg mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(Ygaj op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
split.
{ apply(Yi7o u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(YdFM g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Yo0 mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YXg mid g _ _ eq_refl Placed)Dl(Project 1)Gate). }
refine(Yi5X u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi7q input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->Yse(YeI op)z P ->reached(YeI op)z(Ygai op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhu op)]Yjt ls rt ->reached QG.entry_call start Yjt(set_locals ls(dec_clock s))) ->reached(Ygai op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->scratch_below x rec/\Yi5W bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold Ygai,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygab _ _ _ _(proj1(Ygac 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
split;[exact(Yi7o s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(Yi5X en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFJ en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFC en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3m input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi7p op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (Yi1 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YXg y mid ev rv eq_refl Placed)(Ydcr y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi7r input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk3 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeI op)e site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5W bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgaU price_site price_leaf Y4p price_leaf_closed _ _(proj1(Ygaj op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(Ygap op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi7q input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhu op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YPu s a _ _ _ l ty Call Enter)).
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
Import Parameters.
Import QjI QeF QaC QhV Qbc QaD Qjc QbYM Qlz Q73 QLN Qbai QDG QbYT QbWk Qas QT Q8d QU Qbe QbHz QbI1 Qec Qan Qbj Qah QQu Qgo Qsr QtD QEa QQ QbM QcU Qa9 Qax QtS Qn9 QYK Qac Qai QbL QJ Qab Qaj Q9V QhJ Q6t QY QajV QaK QaQ QN QG Qay QaT Qak Qa0 Qy7 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem Yi7s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Yfm s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yrm s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YTe s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YTe s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Ygb en tx buf)by(apply(Yxa s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Yfef entry z bs tx msg fence first O(YhO en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygb entry tx buf)by(exact(Yxa en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZx entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygb u tx buf)by(exact(Yxa z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf3m u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhO z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YTe mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem Yi7t input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->Yfm en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yrm en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi7u input ctxt s0 k ex ef v lower(ev sp:word 64)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->Ymq ex ef ev msg/\Yfm ex ef bs tx msg fence first.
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
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfE ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y5H input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YB4 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(YfE z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YfE u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPJ input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Hit.
destruct(Ygr en bs tx target Idx(YB4 ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp&Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
pose proof(eq_trans Ft1(eq_trans Ft2(Yke _ _ _ _ Tail2)):Yj ef=Yj z2)as Final.
split.
- split.
+destruct(YgQD input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Sponge target Kp Kb eq_refl Rm)as(_&Cell&_).
destruct(YgUr en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2&_).
exact(eq_trans(proj1(YgV z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+intros a H;rewrite(f_equal(@memory _ _)Final:memory ef=memory z2).
rewrite(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n Yy)with scratchStart;lia)).
exact(Y5F input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- apply(Yvp ex z2 ef bs tx msg fence first Final).
apply(YqA ex en2 z2 bs tx msg fence first).
+apply(Yvp ex z en2 bs tx msg fence first eq_refl).
apply(YqA ex en z bs tx msg fence first).
*apply(Yvp ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
*exact(Yi7t input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Rm Sponge target Kp Kb eq_refl).
+exact(Yi7s en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End QcML.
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
Import QnC Qbc QuQ QKN Qcx Q4l QyV QT QkX Qav QiH QIL Qao QaN Qfo Qws Qzn Qbp QTX QbH Qqh QsF QQ QhK Qac QxL QcMG QcMD QXn Qaf QJ Qab Qaj Qbk QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Section Tail.
Context(o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yi5g o x ev).
Lemma Yi7v(s t:S):Yj t=Yj s ->P s ->P t.
Proof.
intros E(V&W);split;[rewrite(f_equal(@globals _ _)E:globals t=globals s);exact V|].
exact(Y4b o s t ev W(YOM s t ev(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
Qed.
Lemma Yi7w main(s t:S):YH ev ->mapped s ->P s ->fallthrough_check sender_leaf(fun _=>false)main=true ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(YdE8 main s P Yi7v sender_leaf(fun _=>false)_ ltac:(intros ? ? ? Bad;discriminate Bad)main Check s t(reached_root _ _)I Run).
intros q Pass x y R(V&J)E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(Ybm _ _ _ _ E));exact V|].
exact(Y4b o x y ev J(Yi5j ev Fe x y _ _ Store V E)).
- pose proof(YdD _(Yb3 12)q Read x y None(YJ _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Y4b o x y ev J(YOM x y ev Data D B)).
Qed.
End Tail.
Theorem Yi7x op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yi ->reached QG.entry_call start(Yh(Yax op))e -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeI op)e(Yi7U op)m ->rjbL o ev rec m ->Yi5b m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi7U op)m site x ->sender_site site=true ->Yi5g m x ev.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi7U in Tail,At.
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(YfB _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaU _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Ydi m u None(strlit "extend_memory")[Y4t]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "extend_memory")[Y4t]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPu m q _ _ _ ls rt Hq Enter))as Hit.
destruct(YsH start en C Hit)as(amount&Arg&Small).
destruct(Yqp en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Y:Yi5g m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdDm;lia|apply YdDm;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(Yi7v m ev y u Frame(conj V Y))as Pu.
destruct(Yi7W op Op)as(_&_&Spine&_&Check).
destruct(YfM _ _ _ _ _(Q4l.binding_spine_path sender_site YgRr sender_closed _ Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YI _ _ _ _ E Mm)as Mu.
destruct(Yi7w m ev _ u t Fe Mu Pu Check Run)as(_&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Y4b m t x ev W);apply(YOM t x ev(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QTX.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMM.
Module QcMN.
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
Import QjI QaC Qbc Qlz QbYN QbWk Qas QT Q8d QU QbI0 Qan QbFB Qah Qgo QSQ QQ QbM Qa9 QtS Qn9 Qb9j QZM Qac QxL Qai QJ QY QRm QaK QaQ QQ8 QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yi7y input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YHE(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf45 en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
Lemma Yi7z input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->Yfm en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yrm en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(Yf42(Yh guestFn_get_account_optional)en en z key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M At) (reached_root _ _)RM RO BsR TxR MsgR Kp Kb Ka(Yi7y input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)as(_&ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi80 input ctxt initial k en t ret lower(ev sp:word 64)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yal bs tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Ya en(strlit "addr")key ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->Yd7 t bs pl rows n bo arr tx log builder msg fence first/\ Ymq en t ev msg/\Yfm en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(Ygr en bs tx key(proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp&Kb).
pose proof(YgQE input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Addr(proj1 RM))as(_&Cell&_).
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
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yi1 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(Yfem input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(Yi1 y);assumption|].
pose proof(QY.reached_trans _ _ _ _ _ _ Visit At)as Hit.
destruct(Ygr x bs tx key I(or_introl(conj Hi Fit)))as(Kx&Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(YfYN input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit R Kx eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)).
- apply(YqA en y _ bs tx msg fence first).
+apply(YqA en x y bs tx msg fence first).
*exact(proj2(YC4 en x ev bs pl rows n bo arr tx log builder msg fence first(proj1 RM) (YOM en x ev eq_refl eq_refl eq_refl))).
*exact(Yi7z input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D Hit U P B ltac:(lia)R Sponge key Kx Bx eq_refl).
+intros owns R0;exists owns;split;[|auto].
lazymatch goal with|-Y7 ?fin _ _ _ _ _ _=>apply(Yi5h y fin bs tx msg fence first owns R0 Dom Byte)end.
*intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
*intros a _;exact(f_equal(fun d=>fst d a)Data).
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
Import QcLM Qbc Qlz QVy QuQ QbWk Qbtw Qcx Qas QyV QT Qag Qp6 QkX Qav QIL Qck Qan QaF Qaa Qao Qfo Qgo QTX Qsr QsF QQ Qa9 Qac QcMN QcMK QY4 Qbe5 QxL QcME QcMD QXn QYf Qai Qaf Qaq QJ Qab Qaj QY QN QG Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Ynj(YeI op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition Yi81(x:S):=Yi5b x ev bs pl rows n bo arr tx log builder msg fence first/\ Ymq o x ev msg/\Yfm o x bs tx msg fence first.
Lemma Yi82(x y:S):Yi81 x ->Yi5b y ev bs pl rows n bo arr tx log builder msg fence first ->Ymq x y ev msg ->Yfm x y bs tx msg fence first ->Yi81 y.
Proof.
intros(_&C&R)I C' R';exact(conj I(conj(Yq4 o x y ev msg C C')(YqA o x y bs tx msg fence first R R'))).
Qed.
Lemma Yi83(x y:S):Yi81 x ->Yi5b y ev bs pl rows n bo arr tx log builder msg fence first ->Yi5g x y ev ->Yi81 y.
Proof.
intros J Y W;destruct(YC4 x y ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(proj1 J)))W)as(C&R).
exact(Yi82 x y J Y C R).
Qed.
Lemma Yi84(x y:S):Yi81 x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yi81 y.
Proof.
intros J E D B;apply(Yi83 x y J);[|exact(YOM x y ev E D B)].
destruct(proj1 J)as(V&I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(Yi1 x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma Yi85(x y:S):Yj y=Yj x ->Yi81 x ->Yi81 y.
Proof.
intros E J;exact(Yi84 x y J(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma Yi86 main(s t:S)allow:YH ev ->mapped s ->Yi81 s ->fallthrough_check sender_leaf allow main=true -> (forall site f args,allow f=true ->YN site f args ->YdE7 main s Yi81 site f args) ->evaluate(main,s)=(None,t) ->Yi81 t.
Proof.
intros Fe M I Check Calls Run.
refine(YdE8 main s Yi81 Yi85 sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(Yi83 x y J).
+exact(Yi5e ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store(proj1 J)E).
+exact(Yi5j ev Fe x y _ _ Store(proj1(proj1 J))E).
- pose proof(YdD _(Yb3 12)q Read x y None(YJ _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yi84 x y J Data D B).
Qed.
Lemma Yi87 x y f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->YH ev ->mapped x ->Yi81 x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi81 y.
Proof.
intros K Fe M I Enter Run;apply(Yi83 x y I).
- exact(Yi5f ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M(proj1 I)Enter Run).
- exact(Yi5k ev Fe x y f args p ls rt rv K M(proj1(proj1 I))Enter Run).
Qed.
End Transit.
Theorem Yi88 input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->reached(YeI op)e(Yi7O op)z ->Yd7 z bs pl rows n bo arr tx log builder msg fence first ->scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi7O op)z(Yi7U op)m ->Yi81 z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(Yi7W op Op)as(_&Spine&_&Check&_).
destruct(YfM _ _ _ _ _(Qbtw.sequence_spine_path Yr3 YhAY expansion_closed _ Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi81 z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:Yi81 z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi86 z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgX Yr3 _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi7V in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(Yb3 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi84 z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi87 z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi87 z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YYl op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(Ys8 a u e x y Yb5 _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yj x=Yj z).
{ destruct Op as[->| ->].
- destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root(Yi7O 241)z)R Here)as(w&Q&H).
apply(Yi7R _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaU _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi80 input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi82 z ev bs pl rows n bo arr tx log builder msg fence first en y(Yi85 z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y8a en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy]. }
apply(Yi84 z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QTX.reached_byte_order _ _ _ _ Rm).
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
Import Qlz Q73 QVy QuQ Qbd6 QbWk Qbd3 QKN QyV Qb0 QT Qp6 QkX QJo Qav QbW QMm Qan QaF Qao QzK Qfo QbE QaJ Qgo Q8r Qbp QRL Qsr Qpx QLK Qqh QsF QQ QbM Qa9 QYK Qac QcMC QcMK QY4 QcMF Qbe5 QcML QP4 QcM8 QxL QcMM QcMG QcMD QYf QcMO Qai Qaf Qaq QJ Qab Qaj QY QN QG QdS Qak QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi89 input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk3 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeI op)e site x ->lower<=clock x ->forallb(YaF mark allow)(functions guestAst)=true ->route_to Yi3p mark allow(YeI op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->exists z,reached(YeI op)e(Yi7O op)z/\reached(Yi7O op)z site x/\ scratch_below z rec/\Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ exists prior,reached(YeI op)e(paid_tail op)prior/\lower<=clock prior/\ Yd7 prior bs pl rows n bo arr tx log builder msg fence first/\ Ymq prior z ev msg/\Yfm prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No Gap.
destruct(YgaU Yi3p mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi7P op Op)in Edge;unfold Ydd3 in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeP _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaU _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7P op Op);split;reflexivity).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(Yay _ _ _ _ Rest)as Bound.
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi7r input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _ D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as((sp&Sp&BoundSp) &Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi3a input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YPu s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;split;[exists sp;split;[exact(YdcH(set_locals ls(dec_clock s))y sp rv Ms Sp B)|exact BoundSp]|];split;[apply(YfE y);[reflexivity|exact Iy]|];exists s;split;[exact Price|split;[lia|split;[exact(YfE(set_locals ls(dec_clock s))s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];pose proof Fr as(FloorEv&_);destruct(Yi7u input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YPu s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B Sp ltac:(lia)FloorEv)as(Cells&Reg);split;[exact Cells|];lazymatch goal with|-Yfm _ ?fin _ _ _ _ _=>apply(Yvp s y fin bs tx msg fence first eq_refl)end;intros owns Rt;exact(Reg owns(YhO s(set_locals ls(dec_clock s))_ _ _ _ _ _ eq_refl Rt))end.
Qed.
Lemma Yi8A input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->Yae a ev ->reached(YeI op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeI op)e(paid_tail op)z/\lower<=clock z/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ymq z x ev msg/\Yfm z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yk3 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypw a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi89 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgRr D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk ltac:(rewrite(Yi7P op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(YgaU Yr3 sender_site YgRr sender_closed _ _(proj1(Yi7W op Op))z x site(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yi88 input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi7c op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yx _)En:Yx e=Yx a)as E.
split;[exact(conj(YeB a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yee a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9o input ctxt s0 k lower a u e e ev rec Yb5 _ q av D U Saved Site Rd DRun Low Fe Gap Call(fun y b ls rt R Enter=>Yi79 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(Yi6y input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yi7S input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaU _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi7d op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7x op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YC4 m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(Yq4 prior z x ev msg Cp(Yq4 z m x ev msg C1 C2)) (YqA prior z x bs tx msg fence first Reg(YqA z m x bs tx msg fence first R1 R2))).
Qed.
End QcMP.
Module QcMQ.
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
Import Qae2 Qbc QaD QZ Qp6 QU QDd Qbe Qaa Qao Qae0 QQ Qax QxJ Qac QcMI QxL QJ Qab Qaj Qae QeA Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem Yi8B(s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp stop u last,Yn s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yn u stop/\ Y0I s u ev bs tx msg fence first/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\ evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdX en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Fresh:P u).
{ apply(YdF3 s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yab;apply aligned_align.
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
unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+intros owns R;exists owns;split;[|auto].
apply(Yt7 s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,Yab;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem Yi8C(s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\Y0I s z ev bs tx msg fence first) ->Y0I s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x/\Y0I s x ev bs tx msg fence first).
assert(Same:forall x y:St,Yj y=Yj x ->Q x ->Q y).
{ intros x y E(Px&W);split;[|exact(YIH s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx(Px&W)Check E. pose proof(YdD _(Yb3 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_&_&_&_&a&b&R&_).
exact(YIH s x y ev bs tx msg fence first W(YC4 x y ev bs pl rows n bo arr tx log builder msg fence first R(YOM x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yaod _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdF8,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
destruct(Same z mid eq_refl Pz)as(Pmid&Wmid).
assert(Py:Q y).
{ split;[exact(Yo0 mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_&_&_&_&a&b0&R&_).
exact(YIH s mid y ev bs tx msg fence first Wmid(YC4 mid y ev bs pl rows n bo arr tx log builder msg fence first R(YOM mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YTZ YdF9,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTZ,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YTZ gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YTZ gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(Yi8B after fin(strlit "da")YdFB YdFA ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root(proj1 Pa)Decision)as(hp&stop&u&out&_&_&_&_&Wu&Pu&R&RunQ&Eq).
apply(Same out fin Eq);exact(Read YdFA u out _(path_mapped _ _ _ _ Ma R) (conj Pu(YIH s after u ev bs tx msg fence first(proj2 Pa)Wu)) (proj2(proj2 delegation_readers))RunQ).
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
Import Qlz Qbd7 QuQ Qbd6 QbWk Qbd3 Qbd5 QKN QyV Qb0 QT Qp6 QU QkX Q0w QDd Qbe QJo Qav QbW Qan QaF Qaa Qao QzK Qfo QbE QaJ Qgo Qbp Qpx QLK QcLB QsF QEa QQ QbM Qa9 Qac QcMP QcMK QY4 QcLo QcML QcMI QcMQ Qai Q3X Q8h QbFd Qaq QJ Qab Qaj QY QN QG QCI Qak QIU Qhv Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi8D op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 mid bs pl rows n bo arr tx log builder msg fence first ->YdFI mid ev val ->Ydcq mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->Y0I mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YVj,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygab _ _ _ _(proj1(proj2(Ygaj op Op)))Mu R Mark)as(-> & ->).
apply(YIH mid g u ev bs tx msg fence first(pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(Yi7i g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Yo0 mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YXg mid g _ _ eq_refl Placed)Dl(Project 1)Gate).
Qed.
Lemma Yi8E input ctxt s0 k lower(en y:S)ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yjt en ->lower<=clock y ->mapped en ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P en ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")orig ->Yem en bs tx orig ->evaluate(Yjt,en)=(Some(panSem.Return rv),y) -> (forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->Y0I en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(Yi8C en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs&_&Found&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in*.
assert(Path:reached Yjt en(Yh guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold Yjt;econstructor;exact Enter]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(Yi5X en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt&target&Addr&Loc).
destruct(Yi7o en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp&Sp&Bound).
exact(YIH en v z ev bs tx msg fence first(pass_frame en v ev bs tx msg fence first eq_refl) (Yi7u input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Root Path)U Saved ltac:(lia)Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma Yi8F input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->Yse(YeI op)z P ->reached(YeI op)z(Ygai op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhu op)]Yjt ls rt ->reached QG.entry_call start Yjt(set_locals ls(dec_clock s))) ->reached(Ygai op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->Y0I s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold Ygai,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygab _ _ _ _(proj1(Ygac 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_&Bad);discriminate Bad.
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFJ en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFC en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3m input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;pose proof(Yi8E input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved(Real _ _ Enter)ltac:(lia)Ms Fr Gap Floor Order(Same s en eq_refl Live)Ien Aen(or_introl Range)Call Inner)as Pass;refine(YIH s en x ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl) (YIH en y x ev bs tx msg fence first Pass(YIH y mid x ev bs tx msg fence first(pass_frame y mid ev bs tx msg fence first eq_refl)_)));refine(Yi8D op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site[Var Local(strlit "code_address")]Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (Yi1 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YXg y mid ev rv eq_refl Placed)(Ydcr y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi8G input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->Yae a ev ->reached(YeI op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeI op)e(Ygai op)z/\lower<=clock z/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ymq z x ev msg/\Yfm z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yk3 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypw a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(Yi8A input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7P op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi7P op Op);reflexivity).
destruct(YgaU price_site price_leaf Y4p price_leaf_closed _ _(proj1(Ygaj op Op))e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(Ygap op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(Yay _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YIH s mid x ev bs tx msg fence first _ Pass).
refine(Yi8F input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _ D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhu op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(reached_trans _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YPu s q _ _ _ l ty H Enter))).
Qed.
End QcMR.
Module QY5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgS Qbd7 QuQ Qbd4 QKN QbS6 Qb0 QT Qp6 QU QJo Qav QbW QaF Qao QzK QaG Qfo QbE Qgo Qbp Qpx QQ QRk QeY QbS5 QcMI QcMJ QxL QcMR Qai QbFd QoC Qaq QJ Qab Qaj QY QN QG Qe8 QCI Qak QIU Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi8H(s t:S)key f args ev cost:YsM f=Some cost ->mapped s ->YH ev ->YF s ev ->YyC s t key f args ->Yi5g s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Frame:globals z=globals s/\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YDO en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;exact(Yi5i ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxl en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaF m ax)(functions guestAst)=true.
  Lemma Yi8I ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:S)q bound,nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->Yk3 s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Yk3 z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ Y0I s z ev bs tx msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YsM _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaU m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:YyC s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(Yg9y s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;pose proof(Y18 s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;pose proof(proj1 Ps)as(_&_&Stack&_);pose proof(YdEG key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdEF key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&PassZ&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];split;[|cbn[scanned_to];rewrite Price;exact Kz];exact(YIH s(set_var k val(set_locals(locals s)z0))z ev bs tx msg fence first(YC4 s _ ev bs pl rows n0 bo arr tx log builder msg fence first(proj1(proj1(proj2 Ps))) (Yi8H s _ k f args ev cost Price M Fe(proj1 Stack)Bind))PassZ)end end.
Qed.
End PriceReach.
Theorem Yi8J op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->let J:=fun u=>Yk3 u ev rec ev bs pl rows n bo arr tx log builder msg fence first in J e ->reached(YeI op)e goal x ->price_site goal=true ->Y0I e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgRf op Op)as(Cut&_&Sc&_).
destruct(Ygao op Op)as(Scan&Check).
destruct(Yi8I price_site outside_price(Yhu op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&PassZ&Kz).
apply(YIH e z x ev bs tx msg fence first PassZ).
exact(Yi7n op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz(Kz Sc)Rs Mk).
Qed.
Lemma Yi8K input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->Yae a ev ->reached(YeI op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Y0I a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yk3 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypw a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(Yi8G input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YIH a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YIH e mid x ev bs tx msg fence first(Yi8J op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End QY5.
Module Qqi.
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
Import QbSA QgK QgV QaJ Qai QJ QN QG QmJ QT Qab QbS7 QnG QRL QaF Qah QQ Qac Qrt.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSx QgR QaK Qb0 Qhv QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr QbW Qao.
Import ListNotations.
Import Qla QbSC Qcm.
Import QbS8 BBCall QyV Qrm QUF QP4.
Import Qrh QcM8 QcMA QKN QcMC QaG QSp QTM QdA QgT QY5 QcMI.
Import Qiv.
  Definition Yi8L(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->YlQ(dec_clock x).
Lemma Yi8M start lower:Yi8L start lower ->Yi6z start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op bs pl rows n bo arr tx log builder msg fence first(ev&rec&r&t&Fr&Lo&Gap&Stack&RM&Rows&Links).
exact(YgQ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first RM(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.
  Lemma Yi8N(s:state 64 HostMemory.HostMemory)ev rec msg bs pl rows n bo arr tx log builder other fence first:YmQ bs pl rows n bo arr tx log builder other fence first s ->YaC s ev rec ->Ybh s ev msg ->YbV s msg 152/\YbV s msg 160.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&_& (hp&Rows) &_)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
exact(Yyz s hp ev a b msg Rows L).
Qed.
Definition Yi8O(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yam a bs pl rows n bo arr tx log builder msg fence first/\ Ybh a ev msg/\YcC bs tx msg fence first x ev.
Import Qrm.
Theorem Yi8P input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi8L start lower ->Yna start lower ->Yi8O start lower ->Yi6s start lower(fun v=>v=242) (fun a z _=>YgA1 a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8N a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(YgQ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycs a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgAJ start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YTg input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9o input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi79 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi43 input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8K input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5v 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YMb 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5t _(Yi7N input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6y input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem Yi8Q input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi8L start lower ->Yna start lower ->Yi8O start lower ->YgA4 start lower ->YgA0 start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YgA1 a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg5Y start x y u pc Bx Run Ey P2).
exact(Yi8P input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.
Theorem Yi8R input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi8L start lower ->Yna start lower ->Yi8O start lower ->Yi6s start lower(fun v=>v=241) (fun a z _=>YgA5 a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8N a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(YgQ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycs a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgAK start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YTg input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9o input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi79 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi43 input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8K input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5v 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YMb 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycs a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5t _(Yi7N input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi7S input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6y input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem selected_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi8L start lower ->Yna start lower ->Yi8O start lower ->YgA8 start lower ->YgA4 start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgA5 a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg5Y start x y u pc Bx Run Ey P2).
exact(Yi8R input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End Qqi.
Module QcMS.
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
Import QT Qao Qb9 Qbo Q49 Qjy QJ QN QbS4.
Open Scope N_scope.
Definition creation_setup f:=YdB Yia f||bool_decide(f=strlit "get_account").
Definition Yi8S(q:prog 64):=match q with|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f&&negb(bool_decide(f=strlit "extend_memory")) &&negb(bool_decide(f=strlit "get_account")) |_=>false end.
Definition Yi8T:=Eval vm_compute in grow_bad Yi8S[]20.
Definition creation_prefix(double:bool):=before_mark YjF(Yh(if double then guestFn_op_create2 else guestFn_op_create)).
Local Opaque Yi guestAst evaluate Yi8T.
End QcMS.
Module Qp7.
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
Import QgV QJ QN QmJ Qaq QT Qab Qqh QbD.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbq QaR Qa4 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import BBCall.
Import QdA QY5.
  Import QcMS Qky QbF8 QbFA Qkg Qte.
Definition YfG(d:bool):=Yh(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers(d:bool) {F}(e:state 64 F)ev rec:= (d=false ->forall site args,YN site(strlit "get_account")args ->YcR(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\ (forall site f args,(if d then YfYG f else YfY6 f)=true ->f<>strlit "alloc" ->YN site f args ->YcR(creation_prefix d)e(rjbL e ev rec)site f args) /\ (forall en,reached(YfG d)e YbU en ->Yfxp e ev rec en) /\ (forall u2 last2 exn,reached(YfG d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qp7.
Module QcMT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QB4 QRA Q4l Qky Qav Qb9 Qbo QcC Qbd Qaq QJ Qab QN Qp7 QbS4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition Yi8U(q:prog 64):=match q with|Seq(If _(Raise _ _)panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data") |_=>false end.
Definition Yi8V f:=bool_decide(f=strlit "generic_create").
Definition Yi8W(q:prog 64):=match q with|DecCall _ _ f _ _|panLang.Call _ f _=>Yi8V f|_=>false end.
Definition Yi8X:=Eval vm_compute in grow_bad Yi8W[]20.
Definition Yi8Y f:=negb(YdB Yi8X f).
Example generic_origin_tables:forallb(Yrn Yi8U Yi8V)(functions guestAst)=true/\ forallb(YaF(Yip Yi8U(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaF Yi8W Yi8Y)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example generic_op_shape d:excludes_site(Yip Yi8U(fun _=>false))(fun _=>true)(YfG d)=true/\ Yi8U(YfG d)=false/\ checked_binding_spine Yi8W Yi8Y(YfG d)=true/\ before_mark Yi8W(YfG d)=QB4.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.
Lemma YZO d(e en:S):code e=Yi ->reached(YfG d)e YbU en ->exists pre,evaluate(QB4.creation_prefix d,e)=(None,pre) /\Yj en=Yj pre.
Proof.
intros C R.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Ygi Yi8U(fun _=>false)Yi8V D Par(YfG d)e en YbU C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi8W q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi8W Yi8Y Closed _ Spine e x q C At Mark)as Path.
destruct(YAD _ _ _ _ _ Path)as(pre&Run&Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End QcMT.
Module QcMU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QB4 QRA Q4l Qky QcC Qbd Qaq QJ Qab QN Qp7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import QcMT QXM Q49 QaM Qb1J Qbcr Qbcs Qbcq QU Qae Qad Qac QQ.
Import ListNotations.
Lemma Yi8Z target(u:S)p s:caller_path Yi8W target u p s ->YjF target=true ->caller_path YjF target u p s.
Proof.
intros P On.
assert(Off:forall q,Yi8W q=false ->YjF q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply after_seq;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.
Lemma Yi8a d(e en:S):mapped e ->reached(YfG d)e YbU en ->exists u prior ca,caller_path YjF(YDn d)u(creation_body d)e/\ evaluate(creation_cut true d,e)=(None,prior) /\Yn prior ca/\ (w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yab ca(n2w 24))) /\ Ya en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Ygi Yi8U(fun _=>false)Yi8V D Par(YfG d)e en YbU C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi8W q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi8W Yi8Y Closed _ Spine e x q C At Mark)as Path.
assert(First:first_mark Yi8W(YfG d)=Some(YDn d))by(destruct d;vm_compute;reflexivity).
pose proof(Yef0 _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as<-.
destruct Here as[Ef Ea];subst f args.
pose proof(Yi8Z _ _ _ _ Path eq_refl)as P.
destruct(YgaA e x d M P)as(y&z&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(YAD _ _ _ _ _ To)as(prior&E&Frame).
rewrite YgaB in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold Yn;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(Yga7 x d ls rt ca(proj1(path_mapped _ _ _ _ M At))LocalKey Enter).
Qed.
End QcMU.
Module QcMV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QB4 QXM QbdL QbdN Qbcq QlD Qv8 Qan Qcr QaM Qlb QeG QQ Qbd QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Import alignment.
Import QJ QcMU QcMT QgL QU QaK Qky Qp7 Qb3 Qab.
Theorem Yi8b(h en:S)second bs pl rows n bo arr tx log builder msg fence first:mapped h ->Scratch h ->reached(YfG second)h YbU en ->w2n YG<=w2n bs -> (forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->Yam prior bs pl rows n bo arr tx log builder msg fence first) ->exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(Yi8a second h en M At)as(u&prior&ca&Path&Cut&Hp&Room&Arg).
destruct(YZO second h en(proj1 M)At)as(pre&Exec&Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp&old&fresh&warm&L).
pose proof(Ydf prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
specialize(Room Limit).
destruct(Ygbc h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_).
pose proof(Ydf pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YJm prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)) (Yt4 prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(YrX prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yab ca(n2w 24))old fresh warm L New(Ymf ca _)ltac:(lia) (eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
destruct(Ygbh prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yab ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)as(Bot&Region).
exists ca;split;[exact Arg|].
exact(Yci pre en bs tx msg fence first ca(Ya4 pre en _ _ _ _ _ Entry) (conj Al(conj Bot Region))).
Qed.
End QcMV.
Module QcMW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QW6 Qbc5 Qbc8 Qbc4 Q4l Q6Y Qky Qb3b Qaa Qao Qbo QaM Qbd QxL Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Local Abbreviation cut_body:=(before_mark gc_m1 YbU).
Example Yi8c:checked_binding_spine account_mark YgXz cut_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8d(en x:S)site args:code en=Yi ->reached cut_body en site x ->YN site(strlit "get_account")args ->caller_path account_mark sender_site x YbU en/\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgXz YPk _ Yi8c en x site C At Mark)as Path.
change(caller_path account_mark site x(before_mark gc_m1 YbU)en)in Path.
rewrite YgYA in Path|-*.
cbn[before_mark gc_m1 YfY8 sender_read size_guard]in Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfQA _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfQA _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3b.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfQA _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfQA _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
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
Lemma Yi8e(s t:S)ev:YH ev ->YJP s t ev ->Yi5g s t ev.
Proof.
intros(Lo&Hi&_) (G&D&B&W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMW.
Module QcMX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc9 QW6 Qbc5 Qbc8 Qbc4 Qbe9 Qkp Q6Y Qky Qav Qb3b Qb9 QaM QQ Qbd Qac QJ Qab QN QbS4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Definition Yi8f(p:prog 64):bool:=match p with Seq(panLang.Call _ f[Var Local k])_=>bool_decide(f=strlit "warm_address") &&bool_decide(k=strlit "contract_address") |_=>false end.
Definition Yi8g:=Eval vm_compute in grow_bad Yi8f[]20.
Definition Yi8h f:=negb(YdB Yi8g f).
Example warming_closed:forallb(YaF Yi8f Yi8h)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine Yi8f Yi8h YbU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8i(s w:S)k sh f args b:caller_path Yi8f Yhs w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path Yi8f Yhs w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.
Lemma warming_origin(en w:S):mapped en ->reached YbU en Yhs w ->exists x p ls rt rv z,caller_path account_mark sender_site x YbU en/\ QJ.entry_call x(strlit "get_account")sender_args p ls rt/\ evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\Yj w=Yj z/\ FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path Yi8f Yi8h warming_closed YbU warming_spine en w Yhs(proj1 M)At eq_refl)as Path.
rewrite YgYA in Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfQA _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfQA _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3b.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfQA _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfQA _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
assert(AtX:caller_path account_mark sender_site x YbU en).
{ rewrite YgYA;unfold x.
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
destruct(Yi8i _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite YgYE in Next.
destruct(Yi8i _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Tail).
assert(Cx:code x=Yi)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=Yi).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Code&_).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
pose proof(YgYF post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3b.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3b.YUx _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgYI _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcMX.
Module Q9q.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw QW6 QbgF QdA Qb3 Qkp QZ QT Qky QcLx QcMW QcMX Q5Y Qan QaF Qaa QbK Qao QaG Qgo Qsr QQ QbM Qa9 Qac QxL QTM QSp QXn Qai QJ Qab QY QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QQM QlD Qbe9 QcLv QgL Q9p QkJ.
Definition warm_sender(h:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,YH ev/\YF h ev/\empty_word h/\ Yd7 h bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yal bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yl h ev 168=Yl h msg 152.
Definition Y8t(h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YF h ev/\empty_word h/\ Yd7 h bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yal bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yl h ev 168=Yl h msg 152.
Definition Yi8j(s:S)ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\Yky s msg 152/\ Ya s(strlit "contract_address")ca/\Ycj s bs tx msg fence first ca/\ Yd7 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender.
Theorem Yi8k input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->Y8t h ev bs tx msg fence first ->reached YbU h Yhs w ->Yi5B w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Yky h msg 152 ->Yi8j w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygim h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8e h x ev Fr Clear)as Outer.
destruct(YC4 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5s x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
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
destruct(Yi6O input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5C w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Yky w msg 152).
{ apply(Y62 z w msg Frame);apply Linked;apply(Y62 x c msg eq_refl).
refine(Yi66 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yt1 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8f Yi8h warming_closed YbU warming_spine h w Yhs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yeja(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yci z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame) (Yci c z bs tx msg fence first ca Move(Yci x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl) (YT1 h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymo bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)). }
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
Theorem Yi8l input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->Y8t h ev bs tx msg fence first ->reached YbU h Yhs w ->Yi5B w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Yky h msg 152 ->Yi5E w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(Yi8k input ctxt s0 k lower a u h w ev bs tx msg fence first D U P Site Rd Run Low M Sender Reach)as(Row&Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl&rows&n&bo&arr&log&builder&Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End Q9q.
Module QcMY.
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
Import Qbc QgS Qbcp QB4 QNz QBj QT QqB QcM0 QbF8 QkX Qan Qcl Qaa Qao Qb9 Qcr Q49 QsY Qqh QAe QQ Qjy QfP Qbd Qff Qac Qaq QJ QbD Qaj Qbu QlW QN QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi8m(start e:S)ev rec(second:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yb6 e Yc1 Yc0 YG -> (second=false ->forall site args,YN site(strlit "get_account")args ->YcR(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->Yej(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(Yi6Y e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
enough(Scan:forall n q,Yjp(pair_store second n)(effect_function(Yga1 second)5)q=true ->Yej(creation_prefix second)e Q q)by exact(Scan _ _(Yga2 second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(YBB(creation_prefix second)e Q T _(Yp0 _ _ Q T(Yga1 second)_ M 5)M(pair_store second n)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yga1 in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfY5 in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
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
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- intros q Sp.
destruct(Yni q)eqn:L.
+intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(YfxF x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+destruct(Yga3 _ _ _ Sp L)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End QcMY.
Module QcMZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw QW6 QbgF QdA QT Qky QcLO QcMW QbK Qao Qbo QaG Qgo QQ Qac QxL QTM QSp QXn Q3H QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition Yi8n(h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,YH ev/\YF h ev/\empty_word h/\ Yd7 h bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first h ev.
Lemma sender_runtime(h:S):mapped h ->Yi8n h ->YVl(before_mark gc_m1 YbU)h(strlit "get_account")Y8O.
Proof.
intros M(ev&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Fr&Ev&Emp&Idx&Target)site args x p ls rt Here Route Enter.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi8d h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygim h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8e h x ev Fr Clear)as Outer.
destruct(YC4 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5s x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTs x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcMZ.
Module QcMa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB4 QT QcLu Qky QcM4 QU QgL Qbcq QcMV Qkl Q9q QZ Qab QcMT QcMY QcLy QcMZ QcM3 Qan QaF Qao Qcr Q49 Qqh QQ Qa9 QSp Qai QJ QbD Qaj QY QN QG Qp7 QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi8o input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yej(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfG d)e YbU en ->Yi8n en/\ (Yl e ev 168=Yl e msg 152 ->Y8t en ev bs tx msg fence first) /\ Yi64 e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8m start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi43 input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi63 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YZO d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6j e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6Q ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y62 pre en msg Frame(Links H))|]. refine(Yi8b e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(Yl(Yj en)ev 168=Yl(Yj en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcMa.
Module QcMb.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbH Qav QN QT QWD Qbp.
Import words.
Import QbS4 Qb9 QY.
Local Opaque evaluate Yi guestAst.
Import Qky.
Section Cut.
Variables(stop target:prog 64->bool) (allowed:funname->bool).
  Fixpoint enclosing_cut(p:prog 64):option(prog 64):=if stop p then Some p else if target p then None else match p with|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None|Dec _ _ _ b=>enclosing_cut b|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None|_=>None end.
Hypothesis closed:forallb(YaF target allowed)(functions guestAst)=true.
Lemma Yi8p {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->target goal=true ->exists u,reached p s cut u/\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all:try solve[injection Q as<-;exists st;exact(conj(reached_root _ _)Reach)].
all:destruct(target _)eqn:No in Q;try discriminate Q.
all:destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|];pose proof(YfB _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+pose proof(YaU target allowed closed _ _ _ _ Cu L Tail);congruence.
+destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(YaU target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.
Import string.
Import ListNotations.
Definition Yi8q(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce") |Dec k One _ _=>bool_decide(k=strlit "reservoir") |_=>false end.
Definition Yi8r:=Eval vm_compute in grow_bad Yi8q[]20.
Definition Yi8s f:=negb(YdB Yi8r f).
Example nonce_safe_closed:forallb(YaF Yi8q Yi8s)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 Yi8q Yi8s YbU=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8t {F}(en u:state 64 F)branch:code en=Yi ->reached YbU en branch u -> (branch=gc_col \/branch=Yc4) ->exists v,reached YbU en gc_t2 v/\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(Yi8p gc_m2 Yi8q Yi8s nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.
Import Qy3 QbF Qaf.
Local Definition Yi8u(p:prog 64):=match p with|Seq a b=>excludes_site Yi8q Yi8s a&&excludes_site Yi8q Yi8s b|Dec _ _ _ b=>excludes_site Yi8q Yi8s b|panLang.Skip=>true|_=>false end.
Local Lemma Yi8v {F}(s t:state 64 F)p q:Yi8u p=true ->code s=Yi ->reached p s q t ->Yi8q q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(Ya5 _ _ _ _ At)as[[_ E]|(a&u&Edge&Within)];[symmetry;exact E|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[Yi8u]in Check;inversion Edge;subst;try apply andb_true_iff in Check as[H1 H2];exfalso;match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _|- _=>pose proof(YaU Yi8q Yi8s nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.
Local Lemma Yi8w {F} g a b(s y:state 64 F)p:child_run(If g a b)s p y ->y=s/\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with|- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma Yi8x(en u:state 64 HostMemory.HostMemory)branch:code en=Yi ->reached YbU en branch u -> (branch=gc_col \/branch=Yc4) ->reached YbU en gc_t2 u.
Proof.
intros C At Arms.
destruct(Yi8t en u branch C At Arms)as(v&R&Tail).
assert(Mark:Yi8q branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(YJ _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(Ya5 _ _ _ _ Tail)as[[_ Eq]|(q&x&Edge&Within)];[symmetry;exact Eq|].
pose proof(YfB _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- destruct(Ya5 _ _ _ _ Within)as[[_ Eq]|(p&y&Choose&More)];[symmetry;exact Eq|].
destruct(Yi8w _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+exact(Yi8v _ _ gc_col _ eq_refl Cv More Mark).
+exact(Yi8v _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(Ygfw v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exact(Yi8v _ _ Yc4 _ eq_refl Cv Within Mark).
Qed.
Import QcMX Qbe9.
Definition Yi8y:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Yi8z f:=negb(YdB Yi8y f).
Example collision_safe_closed:forallb(YaF gc_m2 Yi8z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut Yi8f gc_m2 Yi8z YbU=Some Yhs.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 Yi8z Yhs=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi90(en u:state 64 HostMemory.HostMemory)branch:code en=Yi ->reached YbU en branch u -> (branch=gc_col \/branch=Yc4) ->exists w,reached YbU en Yhs w/\caller_path gc_m2 gc_t2 u Yhs w.
Proof.
intros C At Arms.
pose proof(Yi8x en u branch C At Arms)as Hit.
destruct(Yi8p Yi8f gc_m2 Yi8z collision_safe_closed _ _ before_collision en u gc_t2 C Hit eq_refl)as(w&Enter&Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 Yi8z collision_safe_closed _ collision_spine w u gc_t2(YJ _ _ C _ _ Enter)Path eq_refl)).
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
Import QB4 Q4l Qky Qav Qbd QJ Qab QN Qp7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import QcMT QcMb QXM QFI Q49 Qak Qaf QbH Qbp.
Example handler_nonce_cut d:enclosing_cut Yi8W Yi8q Yi8s(YfG d)=Some(YDn d).
Proof. destruct d;vm_compute;reflexivity. Qed.
Example after_start_clear:excludes_site Yi8q Yi8s QFI.after_started=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi91 d(e t:S):code e=Yi ->reached(YfG d)e Yc4 t ->exists en,reached(YfG d)e YbU en/\reached YbU en Yc4 t.
Proof.
intros C At.
destruct(Yi8p Yi8W Yi8q Yi8s nonce_safe_closed _ _(handler_nonce_cut d)e t Yc4 C At eq_refl)as(x&Enter&Path).
pose proof(YJ _ _ C _ _ Enter)as Cx.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(b&y&Edge&Within)];[discriminate Bad|].
pose proof(YfB _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold YDn in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx YfY4 Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(YaU Yi8q Yi8s nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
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
Import QTy QdA Qb3 Qv8 Qao Qgo Qaki Qlb QeG QxL QXn Qab QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qbci.
Lemma Yi92(x z:S)bs pl rows n bo arr tx log builder msg fence first hp stop rec:window_output x z hp stop bs rec ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ycb x z bs tx msg fence first.
Proof.
intros Out(RM&Cache&Idx).
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydf x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell) (Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(unfold YgZg;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts")ltac:(unfold YgZg;cbn[List.map List.In];tauto))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YrX x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(YdeY x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(Y1P x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End QcMd.
Module QcMe.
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
Import Qbch Qbci QT Qan Qah QQ Qac Qai QJ QN QG Qb3n Qae.
Import Qbcj QcLc Qbcn QbcY Qb9m QrE QY Qab Qao QU QbM QgT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Import QcMd Qgo Qbce Qbcb Qb3 QdA QaQ QaC Qsr QnN QaG Qlz QxL.
Import Qb9k Qbci QZ Qaa Qat.
Theorem Yi93 input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yl t msg 32=Yl s msg 32/\ YF t ev/\Yd7 t bs pl rows n bo arr tx log builder msg fence first/\ Yfm s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZy _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(f_equal(fun z=>Yl z msg 32)Eq)|].
split;[unfold YF;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(YfE s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(Ya4 s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycs s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf48 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoN s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgZY x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4x input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxW ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxW;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya8 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgZp input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi92 a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(YfE y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
{ assert(E:Yl y msg 32=Yl x msg 32).
{ unfold Yl;refine(Yf44 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark fence(w2n first-w2n fence)_(or_intror(conj eq_refl eq_refl))_).
unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Yl in*;rewrite(f_equal memory Et:memory t=memory b), (window_low _ _ _ _ _ _ Out(msg+n2w 32)%w), (f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold YF;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _(or_introl eq_refl)),Ka by(unfold YxW;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(YfE b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiT x bs tx msg fence first O X R(Ya4 s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:Y7 y bs tx msg fence first Both).
{ refine(proj1(YgZU x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(Ya4 b t _ _ _ _ _ Et Both(Pass Both(Ya4 y a _ _ _ _ _ Ea Both Y))).
Qed.
End QcMe.
Module QcMf.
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
Import QT QU Qao QQM Qah QQ QbM Qac Qai Qaf QJ Qab QnN QY QN QG QaT.
Import SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLO QcLd QcLe QbcY Qfn QbM QY QnN Qan QU.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMe QcLx Qgo QgL QdA QbaF Qlz Qb3 QQM QaG Qsr Qa9.
Import QZ.
Theorem Yi94 input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Yl z msg 32=Yl en msg 32/\ YF z ev/\Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Yfm en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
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
pose proof(Yci en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6O input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yci e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWy mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Yt1 e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YMC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya8 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yi93 input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoN mid x _ _ _ _ eq_refl Bk)Ixx)as(MsgKeep&ActL&IL&Move).
split.
{ unfold Yl;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold YF;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(YfE last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(Ya4 en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(Ya4 mid x _ _ _ _ _ eq_refl X Rm))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.
Theorem Yi95 input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->YF z ev/\Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Yfm en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(Yi94 input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End QcMf.
Module QcMg.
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
Import QbcC QUx QT QcLp Qky QcLf QcLO QcLq Q9p Q5Y Qbo QQ QbM Qkm QJ QjN QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qy3 QW6 QFV QGM QaG Qxy Qaq QeL Qab.
Definition nonce_part(hit:bool):=if hit then gc_col else before_mark Yto Yc4.
  Lemma Yi96(s x:S)ev hit q args:mapped s ->YF s ev ->lreach(nonce_part hit)s q x ->YN q(strlit "increment_nonce")args ->gas_step s x ev/\Y1F s x/\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq Y14 tail)u q x ->hasc(strlit "increment_nonce")tail=false ->u=x/\args=sender_args).
{ intros tail u Path Clear.
destruct(YeE _ _ _ _ _ Path)as[[->_]|[N|(z&_&Z)]].
- contradiction.
- destruct(YFA _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(YfU _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq Y14(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark Yto(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq Y14 tail)))s q x)in R.
destruct(YmH _ _ _ _ _ _ _ R)as[[->_]|(v&_&_&Path)];[contradiction|].
destruct(YeE _ _ _ _ _ Path)as[[->_]|[N|(u&Write&Z)]].
+contradiction.
+exfalso;exact(YfU _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:YgZ3 ev store)by(apply YgZ6;vm_compute;reflexivity).
destruct(G(set_var(strlit "reservoir")v s)x None M A(or_introl eq_refl)Write)as(Step&Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End QcMg.
Module QcMh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw QW6 QbgF QdA QT QcLx QcMW QcMX Q5Y Qaa Qao QaG Qgo Qsr QQ QbM Qac QxL QTM QSp QXn QJ Qab QN Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QlD Qbe9 QgL Q9p.
Import QcMg SiteTracker QFV QGM QcLP QcLO.
Definition Yi97(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YF s ev/\ Yd7 s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")addr/\Yct bs tx msg fence first s addr.
Lemma nonce_read(s:S)hit:mapped s ->Yi97 s ->YVl(nonce_part hit)s(strlit "increment_nonce")Yi4N ->YVl(nonce_part hit)s(strlit "increment_nonce")Yi4O.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0)Edits site args x p ls rt Here Route Enter.
destruct(Yi96 s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:Yi5g s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC4 s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
pose proof(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first s x(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(Ymo bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Read))(Yi5s x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read)) (conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End QcMh.
Module QcMi.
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
Import Qbw QFV QUx QgL QGM Qb3 QT QU Q9p Qaa QaG Qsr QQ QxL QXn Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcMf QcMh QdA Qa9 Qan Qgo Qao.
Definition Yi98(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\Yd7 s bs pl rows n bo arr tx log builder msg fence first/\ Ycj s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yal bs tx/\YH ev/\YF s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender.
Lemma Yi99 input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi98 s ->QJ.entry_call s(strlit "account_deployable")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi97(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi95 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymo bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi9A(s t:S)ev:Yi98 s ->YF s ev ->gas_step s t ev ->Y1F s t ->Yi98 t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi5g s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC4 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YT1 s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymo bs tx msg fence first s t sender Pass Key).
Qed.
End QcMi.
Module QcMj.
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
Import QcLM Qbw QFV QUx QgL QGM Qb3 QT QU QcLb Q9p QaG Qsr QQ QxL QXn Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcMi QdA Qao.
Lemma Yi9B input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi98 s ->QJ.entry_call s(strlit "is_account_alive")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi98(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4w input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yci en z bs tx msg fence first ca Pass(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yci z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y8a en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymo bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya4 z q _ _ _ _ _ eq_refl X(Pass X(Ya4 s en _ _ _ _ _ eq_refl X R))).
Qed.
End QcMj.
Module QcMk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFV QUx QGM Q9p QaG QQ Qbd Qkm QjN QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import QbcC QcMb Qky QJ QY Q6Y Qb3b QaM.
Definition Yi9C ev(p:prog 64):=forall(s u:S),mapped s ->YF s ev ->caller_path gc_m2 gc_t2 u p s ->exists x,reached p s YHi x/\gas_step s x ev/\Y1F s x/\ caller_path gc_m2 gc_t2 u YHi x.
Lemma nonce_decl ev k sh e q:~YgZ0 k ->Yi9C ev q ->Yi9C ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(YfQA _ _ _ _ _ _ _ _ Route eq_refl)as(v&E&Shape&Rest).
destruct(Q(set_var k v s)u M Act Rest)as(x&At&G&L&A).
exists x;split.
- eapply reached_trans;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi9D ev p q:YgZ3 ev p ->gc_m2(Seq p q)=false ->Yi9C ev q ->Yi9C ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qb3b.path_seq _ _ _ _ _ _ Route Off)as(z&Run&Rest).
destruct(Gas s z None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Az:YF z ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q z u(YI _ _ _ _ Run M)Az Rest)as(x&At&H&L&A).
exists x;split.
- exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(YgZ2 _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.
Theorem Yi9E ev:Yi9C ev YU6.
Proof.
apply nonce_decl;[unfold YgZ0;intros[H|H];discriminate H|].
apply Yi9D.
- apply gas_if,YgZ7;[apply YgZ5;unfold YgZ0;intros[H|H];discriminate H|apply YgZ4].
- reflexivity.
- apply nonce_decl;[unfold YgZ0;intros[H|H];discriminate H|].
apply nonce_decl;[unfold YgZ0;intros[H|H];discriminate H|].
apply Yi9D;[apply YgZ6;vm_compute;reflexivity|reflexivity|].
change(Yi9C ev YHi).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold Y1F;intros;reflexivity|exact R].
Qed.
Import QcMj QcMh QcMi QaF QG QbM Qai Qac.
Lemma Ye3x(s w:S)k sh f args b:caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\shape_of v=rt/\ caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.
Theorem Yi9F input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->Yi98 s) ->Yi97 t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi90 en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYV,YgYZ in E,Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3x _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9B input ctxt s0 k lower s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9E ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9A q x ev Post Active Gas Names)as X.
unfold YHi in PathX,Reach.
destruct(Ye3x _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&_&_&End).
pose proof(Qb3b.YUx _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(Yi99 input ctxt s0 k lower x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)).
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
Import QUx QgL QT QU QcLO Q8q Q5Y Qcl Qao QaG QsF QQ Qbm Qkm QJ Qab Qbu QjN QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QdA Q9p QcMi QEK.
Lemma Yi9G(s t:S)ev:mapped s ->Yi5E s ev ->evaluate(YuG,s)=(None,t) ->Yi98 t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read)Run.
destruct(Y9S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi59 s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(Ymo bs tx msg fence first s t sender Move Read))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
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
Import SourceSemantics Parameters.
Import QB4 Qcx Qsa QjP QT QU QbFA Qky QVm Qxy QbW Qao QbE QFI QRN Q49 Qkg Qte Qqh QaM QQ Qbd Qac QJ QbD Qab QY QN QG QSE Qar Q5e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi9H {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yej(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) -> (forall en,reached(Yh guestFn_op_create)e YbU en ->YhyI e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhd _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYC u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YhyK en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QFI.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi9I {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yej(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) -> (forall en,reached(Yh guestFn_op_create)e YbU en ->YhyI e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEM _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYB _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYC u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(YhyL en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhJ e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(YhJ e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YhyK en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4R _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
Theorem Yi9J {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yej(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) -> (forall en,reached(Yh guestFn_op_create2)e YbU en ->YhyI e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create2)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhd _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYI u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YhyK en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QFI.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi9K {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yej(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) -> (forall en,reached(Yh guestFn_op_create2)e YbU en ->YhyI e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create2)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEM _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYB _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYI u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(YhyL en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhJ e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(YhJ e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YhyK en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4R _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QcMm.
Module QcMn.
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
Import BBCall Qqa QB4 Qsa QT QU Qky QbF9 QcMm QbS1 Ql9 QbW QaF Qao Qfo QbE Qkg Qqh QQ Qbd QJ QbD Qab Qaj QgH QY QN QG QdS Qp7 Qar.
Import Q5e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition pair_ready(d:bool) {F}(e:state 64 F)ev rec:=Yej(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ (forall en,reached(YfG d)e YbU en ->YhyI e ev rec en) /\ (forall u2 last2 exn,reached(YfG d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem Yi9L {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(YaY s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,Y8f s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(Yg9h s t ev rec(n2w 240)(fun z=>Y8f s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYD _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9H start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYE _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9I start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem Yi9M {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(YaY s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,Y8f s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(Yg9h s t ev rec(n2w 245)(fun z=>Y8f s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYD _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9J start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYE _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9K start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
    End QcMn.
Module QcMo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeF QT Qab QJ Qau QaT.
Import Parameters.
Open Scope N_scope.
Local Abbreviation mark_created:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yec 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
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
Import QT QcLO QcLR QcLP Qao QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLY.
End QcMp.
Module QcMq.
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
Import QgV QJ QN QG QmJ Qaq QT Qab Qqh QbD QaF Q5e.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbq QaR Qa4 FrameIterationWork BBCopy QbW Qao.
Import ListNotations.
Import BBCall.
Import QdA QY5.
  Import QcMS Qky QbW Qkg.
Import Qp7 QB4.
Definition Yi9N(d:bool) {F}(e:state 64 F)ev rec:= (d=false ->forall site args,YN site(strlit "get_account")args ->YcR(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\ (forall en,reached(YfG d)e YbU en ->YhyI e ev rec en) /\ (forall u2 last2 exn,reached(YfG d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Definition pair_entries {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->YaC s ev rec ->YH ev ->w2n rec+104<=w2n ev -> (reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(YaY s(n2w 240)) ->Yi9N false e ev rec) /\ (reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(YaY s(n2w 245)) ->Yi9N true e ev rec).
End QcMq.
Module QcMr.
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
Import QgV QJ QN QmJ QT Qab Q5e.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbq QaR Qa4 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import BBCall.
Import QY5.
  Import Qky Qkg.
Import Qp7 QB4.
Import QdA.
Definition Yi9O(d:bool) {F}(e:state 64 F)ev rec:= (forall en,reached(YfG d)e YbU en ->YhyI e ev rec en) /\ (forall u2 last2 exn,reached(YfG d)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QcMr.
Module QcMs.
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
Import QgV QJ QN QmJ QcM5 QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpx QaH Qbq QaR Qa4 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import Q2M QJo.
Import QcM6.
Import BBCall QUF QP4.
Import QcM8 QcMA QcMC QcMH QYf QTM QbWk QY5 QcMI.
Import Qiv.
  Import QB4 QcMY.
Import QcLu QdA.
Import QcLO QcLf QcLP QcLT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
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
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLZ QcLT QgV QJ QN QmJ QcM5 QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpx QaH Qbq QaR Qa4 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import Q2M QJo.
Import QcM6.
Import BBCall QUF QP4.
Import QcM8 QcMA QcMC QcMH QYf QTM QbWk QY5 QcMI.
Import Qiv.
  Import QB4 QcMY.
Import QcLu QdA.
Import QcLO QcLf QcLP QcLT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcMs QcMp.
End QcMt.
Module QcMu.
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
Import BBCall BBCopy QdA Qky QcLf Q5e QcLg QcLO QcLP QcLT Q5Y QgV QaF FrameIterationWork Qa4 Qao Qbo Qah Qbq QaR QQ QaH Qac QSp Qai QJ Qab QY QN QG QmJ Qp7 QcMr.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9P ev(en:RunState):=YVl(before_mark gc_m1 YbU)en(strlit "get_account")Y8O/\ (forall s,reached YbU en gc_col s ->YVl gc_col s(strlit "increment_nonce")Yi4O) /\ (forall s,reached YbU en Yhs s ->let root:=before_mark gc_m2 Yhs in Yi5B s ev/\ YVl root s(strlit "is_account_alive")Y8O/\ YVl root s(strlit "account_deployable")deploy_seed).
Definition inputs92(d:bool) (e:RunState)ev rec:= (forall en,reached(YfG d)e YbU en ->Yi9P ev en) /\ (forall u2,reached(YfG d)e Yc4 u2 ->tail_sites e ev rec u2).
Lemma Yi9Q input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz a(YfG d)e ->inputs92 d e ev rec ->Yi9O d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(Yi4a input ctxt s0 k lower a u u2 last2 e ev rec exn D U P Site(reached_trans _ _ _ _ _ _ Rd At)Body Low Fr Gap(T u2 At)I Run). }
intros en At.
destruct(G en At)as(Get&Inc&Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold Y1g in Name;apply bool_decide_spec in Name;subst f.
exact(Yi4J input ctxt s0 k lower a u en e ev rec gc_m1 YbU site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YRv in Name;apply bool_decide_spec in Name;subst f.
exact(Yi4Q input ctxt s0 k lower a u s e ev rec gc_col site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YPA in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(Yi5D s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(Yi53 input ctxt s0 k lower a u s e ev rec gc_m2 Yhs site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(Yi51 input ctxt s0 k lower a u s e ev rec gc_m2 Yhs site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcMu.
Module QcMv.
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
Import BBCall BBCopy QdA QgV FrameIterationWork Qa4 Qao Qbq QaR QaH QJ Qab QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcMu.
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
Import BBCall BBCopy QdA QgV QbW FrameIterationWork Qa4 Qao Qbq QaR QaH QJ Qab QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcMu QZ QkJ.
Import QcMv QgR QbjM Qcl QaG.
  Lemma Yi9R(s:RunState)ev rec msg bs pl rows n bo arr tx log builder other fence first:YmQ bs pl rows n bo arr tx log builder other fence first s ->YaC s ev rec ->Yl s ev 168=Yl s msg 152 ->Yky s msg 152.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&Mem)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
destruct(YgqC s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_&_&A&_).
destruct Mem as(_&_&Link&_).
intros hp P;destruct(A hp P)as(q&H&R).
exists q;split;[|exact R].
rewrite<-L,<-H,!Ybt,Link;reflexivity.
Qed.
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
Import QcLZ.
Import BBCall BBCopy QdA Qky QcLO QcLP QcLT QgV FrameIterationWork Qa4 Qao Qbo Qbq QaR QaH QJ Qab QN QmJ Qp7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcMu.
Import QcMv.
Import QcMw Qxy.
Definition Yi9S(d:bool)(e:RunState):= (forall en,reached(YfG d)e YbU en ->forall s,reached YbU en gc_col s ->YVl gc_col s(strlit "increment_nonce")Yi4N) /\ (forall u2,reached(YfG d)e Yc4 u2 ->YVl(before_mark Yto Yc4)u2(strlit "increment_nonce")Yi4N/\ forall w last ex,tail_active u2 ->reached Yc4 u2 Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4p w).
End QcMx.
Module QcMy.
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
Import Qcx QjP QT Qky Q5e QcLO QcLR QcLP Qxy QaF Qao Qbo Qah Qkg Qte QQ Qac Qai QJ QY QN SiteTracker QG.
Import QaM Qab QaD QcLT QhJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yto Yc4).
Lemma Yi9T input ctxt s0 k lower(a u h last o:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yc4 h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YVl prefix h(strlit "increment_nonce")Yi4O ->qbb o ev rec h ->evaluate(Yc4,h)=(Some(panSem.Return v),last) ->exists w mid,reached Yc4 h Yit w/\qbb o ev rec w/\ evaluate(Yit,w)=(None,mid) /\Yj last=Yj mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:YhyE o ev rec prefix h YUZ).
{ intros site f args Name Here;unfold YUZ,YRv in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4Z input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi4U input ctxt s0 k lower a u h o ev rec Yto Yc4 site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(Yhd _ _ _ _ sc_cut _ _ _ _ _(reached_root Yc4 h)Run)as(w&lst&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YhyF h pre o ev rec _ None YUZ tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Yqf o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(YaE Yit _ _ _ _ eq_refl Bind)as(m&Sc&Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(Yke _ _ _ _ Ret))))).
Qed.
End QcMy.
Module QrH.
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
Import QcLZ.
Import QgR QbSC QgK BBCall BBCopy Qqa QnG QdA QcI QZ Qky QcLr QcMa QcLv QcMc QcMk QcMh QcMl QcMn QcMZ Q9p Q9q Q5Y QgV Qaw QbW Qan QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qah QaJ Qcm Qzy Qgo QbEx QbEy Qcr Qsr Qqh Qbq QaR QQ QaH Qkr Qac Qai Qaz QJ Qab Qaj QY QN QCW QG Qap QmJ Qrm Qp7 QcMu QcMw QcMx.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9U(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->Yi9S d e.
Import Qrm.
Theorem Yi9V input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->Yi9U start lower ->Yi6s start lower(fun v=>v=240 \/v=245) (Y8f).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQG input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9R a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->reached QG.entry_call start(YfG d)e ->Yj e=Yj a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8o input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(YfG d)e YbU en ->reached YbU en Yhs w ->Yi5B w ev/\Yi5E w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi8l input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y62 a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfG d)e YbU en ->reached YbU en branch t -> (branch=gc_col \/branch=Yc4) ->Yi97 t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi9F input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi9G w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
apply(Yi9Q input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit) (Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi5J w ev Mw Seed)|]].
exact(Yi5r input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi91 d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h Yc4 AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4u input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi9L start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready false e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi9M start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready true e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
Theorem Yi9W input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->Yi9U start lower ->YgAH start lower ->YgA8 start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg5Y start x y u pc Bx Run Ey P2).
exact(Yi9V input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End QrH.
Module QKZ.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbH Qav QN QT QWD Qbp.
Import string.
Import Qyp Qky Qxy QjP Qhf QR3.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition Yi9X f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(YaF start_mark Yi9X)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Inductive start_spine:prog 64->Prop:= |start_here:start_spine YWV|start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b) |start_seq a b:Yto(Seq a b)=false ->excludes_site start_mark Yi9X a=true ->start_spine b ->start_spine(Seq a b) |start_bind k sh f args b:Yi9X f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine Yc4.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.
Lemma Yi9Y {F} s f args b ls rt w:code s=Yi ->QJ.entry_call s f args b ls rt ->Yi9X f=true ->reached b(set_locals ls(dec_clock s))Yit(w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(YeP start_mark Yi9X start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(YaU start_mark Yi9X start_excluded b(set_locals ls(dec_clock s))_ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.
Lemma Yi9Z {F} p(s w:state 64 F):start_spine p ->code s=Yi ->reached p s Yit w ->caller_path Yto YWV w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;destruct(Ya5 _ _ _ _ Reach)as[(Bad&_)|(q&u&Edge&Tail)];try discriminate Bad;pose proof(YfB _ _ _ _ C Edge)as Cu.
- unfold YWV in Edge;inversion Edge;subst.
+destruct(Ya5 _ _ _ _ Tail)as[(_& ->)|(b&v&Enter&Next)];[apply at_mark;reflexivity|].
unfold Yit in Enter;inversion Enter;subst;exfalso.
eapply Yi9Y;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(b&v&Enter&Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+pose proof(YaU start_mark Yi9X start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+eapply after_seq;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+exfalso;eapply Yi9Y;[exact C|eassumption|exact H|exact Tail].
+eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.
Example begin_excluded:forallb(YaF Yto Yi9X)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine Yto Yi9X Yc4=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi9a {F}(s w t:state 64 F):code s=Yi ->reached Yc4 s Yit w ->reached Yc4 s YWV t ->w=t.
Proof.
intros C At Other.
exact(Ycch Yto Yi9X begin_excluded Yc4 s w t YWV begin_spine C eq_refl(cut_path_reaches _ _ _ _ _(Yi9Z _ _ _ start_spine_checked C At))Other).
Qed.
Lemma Yi9b {F}(s w last:state 64 F)ex:code s=Yi ->reached Yc4 s Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->exists t,evaluate(Yc4,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(YWV,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold YWV;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(Ykr _ _ _ _ _(Yi9Z _ _ _ start_spine_checked C At)_ _ B)as(t&Done&_).
now exists t.
Qed.
End QKZ.
Module QIV.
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
Import QFV QgL Qyp QGM Qy3 QdA QU Qky Qan Qaa Qao QaG Quh QCS QQ QxL QJ QN Qdf Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition Yi9c(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,YH ev/\YF s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "contract_address")ca/\Ycj s bs tx msg fence first ca.
Lemma Yi9d(s t:S)ev:Yi9c s ev ->gas_step s t ev ->Y1F s t ->Yi9c t ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Yi5g s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC4 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ymo bs tx msg fence first s t sender Pass Key) (conj _(conj Floor(conj _(YT1 s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Ysm s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Lemma Yi9e(s t:S)ev r:mapped s ->YF s ev ->Yq7 r ->evaluate(Yc4,s)=(r,t) ->exists u last,reached Yc4 s(YOI false)u/\gas_step s u ev/\Y1F s u/\ evaluate(YOI false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YOI false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YOI false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached Yc4 s(Seq store(YOI false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:YgZ3 ev store)by(apply YgZ6;vm_compute;reflexivity).
assert(L:Y1F s x).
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
End QIV.
Module QIQ.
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
Import QbZM QgL QSS QbfG QwQ Qbfg QbZA Qbf6 QdA QFl Qb3 Qez QT QEd QU QcLH Qan QaF Qah Quh QQ QbM Qac Qai QJ Qab Qaj QY QN Qdf QG Qat Qbs Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9f input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Yct bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ Ycb en t bs tx msg fence first/\ (forall a,YC msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YYc input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yos tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgSX en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&Msg).
pose proof(YgSu en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj(fun X H=>proj1(proj2 Step X H))Msg)).
- destruct(YggQ en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&Keep&High&Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem Yi9g input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Yct bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall a,YC msg 176 a ->memory t a=memory s a) /\ Tables t/\Ycb s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ycb s z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory s a)).
{ intros g z val At E Arg Get.
pose proof(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yci s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YWd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y1h input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yci g z _ _ _ _ _ _ Keep Created).
- split;[|intros a C;rewrite(Words a C),(f_equal memory E:memory g=memory s);reflexivity].
exact(Yfc s g z _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(Ygg1 s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Ysm z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yci z u _ _ _ _ _ _(fun X H=>proj1(Yxh z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi9f input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as(Final&Keep&Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yn in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
unfold YC in C;lia. }
split;[exact(Yef last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(Yfc s z t _ _ _ _ _ Rz _).
refine(Yfc z u t _ _ _ _ _(fun X H=>proj1(Yxh z u _ _ _ _ _ hp top Frame X H))_).
exact(Yfc u last t _ _ _ _ _ Keep(Ya4 last t _ _ _ _ _ End)).
Qed.
Theorem Yi9h input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Yct bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ycb s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(Yi9g input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End QIQ.
Module QcMz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgL QJn Qyp QKp QHA Qy3 QZ QU Qky QcLZ QKZ Qxy QbW Qan Qao Qbj QaG QQ Qac QJ QY Qnl QN Qdf Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9i(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:mapped s ->reached Yc4 s Yit w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->YH ev ->YaC s ev rec ->Y1i s a ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Ycj a bs tx msg fence first ca ->Yi4p w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:Yq7(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(YggF a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yggf x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9a s w site(proj1 M)Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(Yggj a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(Yci a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yje a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End QcMz.
Module QcN0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgL QJn Qyp QKp QHA Qy3 QZ QU Qky QcLZ QKZ Qxy QbW Qan Qao Qbj QaG QQ Qac QJ QY Qnl QN Qdf Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qb3 QdA.
Definition Yi9j(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Ycj s bs tx msg fence first ca/\ Yl s m 16=panSem.Word sender/\Yct bs tx msg fence first s sender/\ Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Definition Yi9k(s w:S):=Yi9j w/\exists a,reached Yc4 s(nonce_tail false)a/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").
Theorem Yi9l(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached Yc4 s Yit w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->YH ev ->YaC s ev rec ->Y1i s a ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Ycj a bs tx msg fence first ca ->Yct bs tx msg fence first a sender ->Yi9k s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:Yq7(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(YggF a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yggf x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9a s w site(proj1 M)Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:Ycb a site bs tx msg fence first).
{ intros owns R.
refine(Yje a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(Yggj a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Yci a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yci a site _ _ _ _ _ _ Keep R)].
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
Import QgL QwQ Qyp Qy3 QdA Qb3 Qez QU Qky QIV QD4 QcLZ QAO QIQ QcMz QKZ Qxy QbW QaF Qah QQ QbM Qac Qai QJ QY QN Qkl QG.
Import ListNotations.
Theorem Yi9m input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->Yi9c s ev ->YaC s ev rec ->reached Yc4 s Yit w ->evaluate(Yc4,s)=(Some(panSem.Return v),last) ->Yi9k s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(Flow:Yq7(Some(panSem.Return v)))by(left;now exists v).
destruct(Yi9e s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9d s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Ygfy x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoH x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Yct bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9h input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YoH fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yci en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9l s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(Yfq s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4K en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yci fin after _ _ _ _ _ _(Ya4 fin after _ _ _ _ _ Out) (Yci en fin _ _ _ _ _ _ Keep R)).
Qed.
End QcN0.
Module QcN1.
Import Base.
Import words.
Import panSem.
Import QaC QZ Qlc Qaa Qcy Qbi QaK QVo Qat Qau QaT Qae Qkh Qa0 Qfk.
Import Qbci QdJ QbG.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yi9n {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop rec:Yam s bs pl rows n bo arr tx log builder msg fence first ->window_output s t hp stop bs rec ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec).
Proof.
intros Tables[Ptr Stop Al(Span&Limit)G Domain Byte Keep High]Floor Rows.
assert(Owned:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&Before&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(Yih s t tx Floor);intros spec Member;exact(RecordCell _(transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap&row&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first spec(Yq row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya9 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(Yrw t hp stop row Span).
apply(YeU s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Low Wide b len Seg)as(Min&Len&Top).
specialize(Apart _ _ b len Owned Seg).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YC in Cell;apply Keep;lia.
Qed.
End QcN1.
Module QcN2.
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
Import Qbch Qbci QT Qan Qah QQ Qac Qai QJ QN QG Qb3n Qae.
Import Qbcj QcLc Qbcn QbcY Qb9m QrE QY Qab Qao QU QbM QgT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Import QcMd Qgo Qbce Qbcb QdA Qsr QnN QaG QxL.
Import QbfH QbfI Qdf Qaj QcN1.
Theorem Yi9o input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZy _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yef s t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycs s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf48 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoN s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yef s x _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(YggS x y bs pl rows n bo arr tx log builder msg fence first key r Mx Ixx Kx(fun hp row=>YggT x bs 72 20 key hp row Bx)Mark)as(Iy&_).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4x input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxW ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxW;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya8 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgZp input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yef y a _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout&Ind&Fields&Links).
pose proof(Yi9n a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf&Tl).
pose proof(YgZY x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(Yi92 a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(YfE y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb&_&Ib) &_).
exact(Yef b t bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
End QcN2.
Module QcN3.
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
Import QT QU Qao QQM Qah QQ QbM Qac Qai Qaf QJ Qab QnN QY QN QG QaT.
Import SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLO QcLd QcLe QbcY Qfn QbM QY QnN Qan QU QcN2 QSS Qdf Qaj.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMe QcLx Qgo QgL QdA QbaF Qb3 QQM QaG Qsr Qa9.
Theorem Yi9p input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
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
pose proof(Yci en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6O input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yci e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWy mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Yt1 e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YMC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya8 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Y1h input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yef en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)eq_refl CeKey Sponge Get ltac:(lia))as(Mid&_).
pose proof(Yi9o input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoN mid x _ _ _ _ eq_refl Bk)Ixx(Yef mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(Yef last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End QcN3.
Module QcN4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QW6 QbgF QdA QT QcLx QcMW QcMX Q5Y Qan Qaa Qao QaG QQ QbM Qac QxL QTM QXn QJ Qab QN Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QlD Qbe9 QgL Q9p.
Import QcMg SiteTracker QFV QGM QcLP QcLO.
Import Quh Qbs Qdf QFl Qad Qae.
Definition Yi9q(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YF s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")addr/\Yct bs tx msg fence first s addr/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Lemma Yi9r(s:S)hit:mapped s ->Yi9q s ->YVl(nonce_part hit)s(strlit "increment_nonce")Yi4N.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0&J&Floor)site args x p ls rt Here Route Enter.
destruct(Yi96 s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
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
refine(conj(Ysm s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F) (conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(Yci s c _ _ _ _ _ _(fun X H=>proj1(Yxh s c _ _ _ _ _ hp hp F X H))Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End QcN4.
Module QcN5.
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
Import Qbw QFV QUx QgL QGM Qb3 QT QU Q9p Qaa QaG Qsr QQ QxL QXn Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcMf QcMh QdA Qa9 Qan Qgo Qao.
Import QcN3 QcN4 Qdf Quh Qbs Qae Qad.
Definition Yi9s(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\Yd7 s bs pl rows n bo arr tx log builder msg fence first/\ Ycj s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yal bs tx/\YH ev/\YF s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma Yi9t input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9s d s ->QJ.entry_call s(strlit "account_deployable")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->Yi9q(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi95 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9p input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yef s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yef z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)Floor)))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymo bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi9u(d s t:S)ev:Yi9s d s ->YF s ev ->gas_step s t ev ->Y1F s t ->Yi9s d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi5g s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC4 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YT1 s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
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
End QcN5.
Module QcN6.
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
Import Qbc QgL Qb3 QT QU Qan Qah Qgo Qsr QQ QbM Qbd Qac Qai QJ Qab QY QN QG Qay QcLM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Import QbfI Qdf QcN5 Qaj QUx QcLb QcLM SiteTracker Qbw QdA QaG Qsr Qao.
Theorem Yi9v input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YD bs) ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ycj en bs tx msg fence first key ->Ya en(strlit "addr")key ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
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
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yj z=Yj last)by(rewrite<-Out;reflexivity).
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(YfE en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci en x bs tx msg fence first key(Ya4 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlY x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
destruct(YggU input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key D Site U P ltac:(lia) (Yef en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)Floor Arg Tx Bl B)as(Post&_).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
exact(Yef last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ez)(f_equal memaddrs Ez)(f_equal be Ez) (Yef y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi9w input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9s d s ->QJ.entry_call s(strlit "is_account_alive")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi9s d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4w input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yci en z bs tx msg fence first ca Pass(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yci z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y8a en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymo bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya4 z q _ _ _ _ _ eq_refl X(Pass X(Ya4 s en _ _ _ _ _ eq_refl X R))).
- refine(Yef z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9v input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr(Yef s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
End QcN6.
Module QcN7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFV QUx QGM Q9p QQ Qbd Qkm QjN QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import QbcC QcMb Qky QJ QY Qb3b QaM QcMj QcMh QcMi QaF QG QbM Qai Qac QcMk QcN6 QcN5 QcN4 QwQ Qez.
Theorem Yi9x input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->Yi9s a s) ->Yi9q t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi90 en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYV,YgYZ in E,Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3x _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9w input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9E ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9u a q x ev Post Active Gas Names)as X.
unfold YHi in PathX,Reach.
destruct(Ye3x _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3b.YUx _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yi9t input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcN7.
Module QrK.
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
Import BBCopy Qqa QdA QcI QZ Qky QcN4 Qxy QgV QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qgo Qbq QaR QQ QaH Qkr Qac Qaz QJ Qab QY QN QCW QG Qap QmJ Qp7 QrH.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9y(d:bool)(e:RunState):= (forall en,reached(YfG d)e YbU en ->forall s,reached YbU en gc_col s ->Yi9q s) /\ (forall u2,reached(YfG d)e Yc4 u2 ->Yi9q u2/\ forall w last ex,tail_active u2 ->reached Yc4 u2 Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4p w).
Definition Yi9z(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->Yi9y d e.
Lemma YiA0 start lower:mapped start ->Yi9z start lower ->Yi9U start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9r s true(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9r h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End QrK.
Module QrN.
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
Import BBCopy Qqa QUx QdA QcI QZ Qky QcN5 QcN7 QcN4 QcMc Qxy QgV QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qgo Qbq QaR QQ QaH Qkr Qac Qai Qaz QJ Qab QY QN QCW QG Qap QmJ Qp7 QrK.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiA1(a:RunState)(d:bool)(e:RunState):= (forall en,reached(YfG d)e YbU en ->forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->Yi9s a s) /\ (forall u2,reached(YfG d)e Yc4 u2 ->forall w last ex,tail_active u2 ->reached Yc4 u2 Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4p w).
Definition YiA2(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YiA1 a d e.
Lemma YiA3 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YiA2 start lower ->Yi9z start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(YfG d)e YbU en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) ->Yi9q t).
{ intros en branch t V R Arms.
exact(Yi9x input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi91 d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
End QrN.
Module QcN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QUx QgL QZ Qlc QT QU Q8q QkJ Qaa Qao Qgo Qsr QQ Qbm Qab Qaj Qcy QDq QsM Qbi QaK QN Qat Qdf Qau QrE QaT Qae QdJ QbC Qkh Qa0 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma YiA4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb8 s tx ->(forall spec,List.In spec tx_rows ->Ygy s tx spec) ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ Yb8 t tx/\(forall spec,List.In spec tx_rows ->Ygy t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yl s msg 152=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpY s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfK _ _)Away base len Own));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yl;apply(W _ _ _ L Le End(proj1(YfK _ _)Away _ _ Own)).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YM3 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yih s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->Ygy s tx spec ->Ygy t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yn in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybq s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.
Theorem YiA5 {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->Yky s msg 152 ->Ya s(strlit "contract_address")ca ->Ycj s bs tx msg fence first ca ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YuG,s)=(None,t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi59 s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yij s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
destruct(Yef s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_&_&TF&Links).
destruct(YiA4 en fin bs pl rows n bo arr tx log builder msg fence first(Yq r)ca(n2w 1)rv Rm TF Links SlotE Me Tab Key V SetCall)as(_&_&Tfin&Lfin).
destruct(Y9S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)as(_&_&It&_).
destruct(YfE t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)as(Rf&_&Read).
exact(Yef fin t bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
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
Import QUx QgL QZ QT QU QcLO Q8q Q5Y QkJ Qan Qcl Qao QaG Qgo QsF QQ Qbm Qkm QJ Qab Qbu QjN QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qa9 QdA Q9p QcMi QEK QcN8 QcN5 Qdf.
Definition YiA6(a s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\Yky s msg 152/\ Ya s(strlit "contract_address")ca/\Ycj s bs tx msg fence first ca/\ Yd7 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma YiA7(a s t:S)ev:mapped s ->YiA6 a s ev ->evaluate(YuG,s)=(None,t) ->Yi9s a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y9S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi59 s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(YiA5 s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ymo bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcN9.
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
Import QcLZ QcLT.
Import BBCopy Qqa QUx QdA QcI QZ Qky Qxy QgV QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qgo Qbq QaR QQ QaH Qkr Qac Qaz QJ Qab QY QN QCW QG Qap QmJ Qp7 QrK.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QrN QcN9.
Definition YiA8(a:RunState)(d:bool)(e:RunState):= (forall en,reached(YfG d)e YbU en ->forall w,reached YbU en Yhs w ->exists child,YiA6 a w child) /\ (forall u2,reached(YfG d)e Yc4 u2 ->forall w last ex,tail_active u2 ->reached Yc4 u2 Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4p w).
Definition YiA9(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YiA8 a d e.
Lemma YiAA start lower:mapped start ->YiA9 start lower ->YiA2 start lower.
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
exact(YiA7 a w s child(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
End QrF.
Module Q2E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw QW6 QbgF QdA Qb3 Qkp QZ QT Qky QcLx QcMW QcMX Q5Y Qan QaF Qaa QbK Qao QaG Qgo Qsr QQ QbM Qa9 Qac QxL QTM QSp QXn Qai QJ Qab QY QN QG Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QQM QlD Qbe9 QcLv QgL Q9p QkJ QcN9 QDt QSS Qdf Quh Qbs Qae Qaj.
Definition YK3(a h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YF h ev/\empty_word h/\ Yd7 h bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yal bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yl h ev 168=Yl h msg 152/\ Ybu h bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Theorem YiAB input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YK3 a h ev bs tx msg fence first ->reached YbU h Yhs w ->Yi5B w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Yky h msg 152 ->YiA6 a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygim h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8e h x ev Fr Clear)as Outer.
destruct(YC4 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5s x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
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
destruct(Yi6O input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5C w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Yky w msg 152).
{ apply(Y62 z w msg Frame);apply Linked;apply(Y62 x c msg eq_refl).
refine(Yi66 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yt1 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8f Yi8h warming_closed YbU warming_spine h w Yhs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yeja(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yci z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame) (Yci c z bs tx msg fence first ca Move(Yci x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl) (YT1 h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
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
-- exact(Yi44 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(Y1h input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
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
End Q2E.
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
Import QB4 QT QcLu Qky QcM4 QU QgL Qbcq QcMV Qkl Q9q QZ Qab QcMT QcMY QcLy QcMZ QcM3 Qan QaF Qao Qcr Q49 Qqh QQ Qa9 QSp Qai QJ QbD Qaj QY QN QG Qp7 QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q2E QdJ Qkh Qa0.
Lemma YiAC input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfG d)e YbU en ->Yb8 en tx/\ forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yej(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfG d)e YbU en ->Yi8n en/\ (Yl e ev 168=Yl e msg 152 ->YK3 a en ev bs tx msg fence first) /\ Yi64 e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8m start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi43 input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi63 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YZO d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6j e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6Q ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y62 pre en msg Frame(Links H))|]. refine(Yi8b e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(Yl(Yj en)ev 168=Yl(Yj en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcNA.
Module QcNB.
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
Import QbdE QB4 Qbuh QTy Qbcv Qbcu Qbcq QNz QBj QZ QT QcLs QcLt QcM0 QcLy QcM1 QkX Qan Qao Qcr Q49 Qqh QAe QQ Qff Qac QxL Qaq QJ QbD Qaj QN Qaa Qv8 QcM2 QG Qae Qad QcLv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcM3 QcN1 Qbci Qdf Qds Quh Qbs QXn.
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition YiAD builder(x:S):=rjbL e ev rec x/\(Yi6P ev bs pl rows n bo arr tx log msg fence first builder x/\ Yl x ev 168=Yl e ev 168/\Yl x msg 152=Yl e msg 152/\Yi64 e x msg) /\ Ybu x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiAE builder(x z:S):YiAD builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yl z ev 168=Yl x ev 168 ->YiAD builder z.
Proof.
intros(Ix&L&R&Reads&Fields&Links)Iz C W.
pose proof(Yi6g e ev rec bs pl rows n bo arr tx log msg fence first builder x z(conj Ix L)Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct C as((D&B&G&Keep) &_).
refine(Ysm x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold Yn;rewrite G by(unfold YmU;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold YmU;cbn[List.map List.In];tauto.
- apply G;unfold YmU;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma YiAF builder second early:mapped e ->Yb6 e Yc1 Yc0 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y6j(creation_cut early second)e(YiAD builder).
Proof.
intros M Layout Floor Fe Gap.
apply YgaG;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as(Ix& (Live&A&B0&Link) &R&Reads&Fields&Links).
assert(Window:window_output x z hp(Yab hp size)bs(n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold YgZg in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(Yi9n x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf&Tl).
pose proof(Yi6S ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(Yi6X x z e ev rec hp _ Fe Gap Out Ix) (conj(conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Ydf x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi6S ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi66 x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yl.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&Roof&_).
change(w2n ev+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygb4 e en second _ M Layout(Yga5 early second e en f args Visit))as ScratchE.
destruct(YgaJ en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgaH x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaI entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6V entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6W entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem YiAG builder(start:S) (second early:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb6 e Yc1 Yc0 YG -> (second=false ->forall site args,YN site(strlit "get_account")args ->YcR(creation_prefix second)e(YiAD builder)site(strlit "get_account")args) ->Yej(creation_cut early second)e(YiAD builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(YiAF builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=YiAD builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(YiAE builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YOM x z ev E D B)|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yjp(sender_pair second 2)(effect_function(Yi6Z second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yjp(sender_pair second depth)(effect_function(Yi6Z second)5)q=true ->Yej(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YBB(creation_cut early second)e Q T _(Yp0 _ _ Q T(Yi6Z second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6h e early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6h e early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgX YjF _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(YiAE builder x z(conj Ix Len) (YGO start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi6f start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5x start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhC5 in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(YiAE builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6e ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(YiAE builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6d ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6a _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcNB.
Module QcNC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB4 QdA QT QcLu QcLx QcLy QcLz QcM3 Qod Qan QaF Qao Q49 QsF QQ Qa9 Qac Qai Qaq QJ QbD QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcM4 QcNB Qdf QSS QDt.
Lemma YiAH input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(YiAD e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(Yi6k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ys8 a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6T start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yef x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi44 input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(Y1h input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QcNC.
Module QcND.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB4 QT QcLu Qky QcM4 Qbcq QcMV Q9q Qab QcMT QcMY QcLy QcMZ QcM3 Qan QaF Qao Qcr QQ Qa9 Qai QJ Qaj QY QN QG Qp7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q2E QdJ Qkh Qa0 QcNB QcNC Qdf.
Lemma YiAI input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yb8 e tx -> (forall spec,List.In spec tx_rows ->Ygy e tx spec) ->forall en,reached(YfG d)e YbU en ->Yb8 en tx/\ forall spec,List.In spec tx_rows ->Ygy en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YZO d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:YiAD e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:YiAD e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(YiAG e ev rec bs pl rows n bo arr tx log msg fence first builder start d false C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(YiAH input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(Yef pre en bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QcND.
Module QcNE.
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
Import Qbw Qlz QbcC QUx QgL QwQ QGM QdA Qb3 Qez QT QU Qky QIV QcMf QcN6 QcN3 QcN5 QcMb QcMk Qb3b QaF Qsr QQ QbM Qbd Qac Qai QJ QY QN Qdf QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Lemma YiAJ input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9s d s ->QJ.entry_call s(strlit "account_deployable")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,Yi9c(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi95 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9p input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yef s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qlz.Yfm s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yef z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YT1 s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ymo bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiAK input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->Yi9s a s) ->exists child,Yi9c t child.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi90 en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYV,YgYZ in E,Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3x _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9w input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9E ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9u a q x ev Post Active Gas Names)as X.
unfold YHi in PathX,Reach.
destruct(Ye3x _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3b.YUx _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiAJ input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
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
Import QgL QwQ Qyp Qy3 QdA Qb3 Qez QU Qky QIV QD4 QcLZ QAO QIQ QcMz QKZ Qxy QbW QaF Qah QQ QbM Qac Qai QJ QY QN Qkl QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiAL input ctxt s0 k lower(d u s w last:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->Yi9c s ev ->YaC s ev rec ->reached Yc4 s Yit w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4p w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9b s w last ex(proj1 M)Sc Fault)as(t&Run).
assert(Flow:Yq7(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(Yi9e s t ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9d s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Ygfy x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoH x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Yct bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9h input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YoH fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yci en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9i s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(Yfq s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4K en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
End QcNF.
Module Qrd.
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
Import QgR QbSC QgK BBCall BBCopy Qqa QdA QcI QZ Qky QcLv QcMc QgV Qaw QbW Qan QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaJ Qcm Qzy Qgo QbEx QbEy Qcr Qsr Qqh Qbq QaR QQ QaH Qkr Qac Qai Qaz QJ Qab Qaj QY QN QCW QG Qap QmJ Qp7 QcMu QcMw QcMx.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QrF QcNA Q2E QcN9 QdJ Qkh Qa0 Qci QbE QaG QcND Qdf QcN5 QUx QcNE QcNF QcMc Qky.
Definition YiAM(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb8 a tx/\ (forall spec,List.In spec tx_rows ->Ygy a tx spec).
Lemma YiAN input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YiAM start lower ->YiA9 start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQG input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9R a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(Ymi start x Yb9 lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ At(Ycl head x Past))Tx)as Arena.
assert(Pb:Yae a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yef a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiAI input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAC input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfG d)e YbU en ->forall w,reached YbU en Yhs w ->YiA6 a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(YiAB input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y62 a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex(child&r&Stack)Sc Fault.
destruct(Yi91 d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbU en Yhs b ->evaluate(YuG,b)=(None,s) ->Yi9s a s).
{ intros b s R RunW;exact(YiA7 a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(YiAK input ctxt s0 k lower a u en h Yc4 D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(YiAL input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
Qed.
End Qrd.
Module QhZ.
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
Import QgR QbSC QgK BBCall BBCopy QdA QcI QZ Qky QcLv QcMc QgV Qaw QbW Qan QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QaJ Qcm Qzy Qgo QbEx QbEy Qcr Qsr Qqh Qbq QaR QQ QaH Qkr Qac Qai Qaz QJ Qab Qaj QY QN QCW QG Qap QmJ Qp7 QcMu QcMw QcMx.
Import QcN0 QcN7 QcN4 Qrd QrH QrK QrN QrF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QrF QcNA Q2E QcN9 QdJ Qkh Qa0 Qxy Qci QbE QaG QcND Qdf QcN5 QUx QcNE QcNF QcMc Qky.
Definition YiAO(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->Yi9S d e.
Definition YiAP(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->Yi9y d e.
Lemma YiAQ start lower:mapped start ->YiAP start lower ->YiAO start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9r s true(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9r h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
Definition YiAR(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YiA1 a d e.
Lemma YiAS input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YiAR start lower ->YiAP start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(YfG d)e YbU en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) ->Yi9q t).
{ intros en branch t V R Arms.
exact(Yi9x input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi91 d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
Definition YiAT(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YiA8 a d e/\ forall h,reached(YfG d)e Yc4 h ->tail_active h ->forall w last v,reached Yc4 h Yit w ->evaluate(Yc4,h)=(Some(panSem.Return v),last) ->Yi9k h w.
Lemma YiAU start lower:mapped start ->YiAT start lower ->YiAR start lower.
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
exact(YiA7 a w s child(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
Definition YA5(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb8 a tx/\ (forall spec,List.In spec tx_rows ->Ygy a tx spec).
Lemma YiAV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->YiAT start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQG input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9R a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(Ymi start x Yb9 lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ At(Ycl head x Past))Tx)as Arena.
assert(Pb:Yae a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yef a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiAI input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAC input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfG d)e YbU en ->forall w,reached YbU en Yhs w ->YiA6 a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(YiAB input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y62 a e msg Ea Init))). }
assert(Both:forall h,reached(YfG d)e Yc4 h ->tail_active h ->forall w last v(failed:bool),reached Yc4 h Yit w -> (if failed then evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")v),last)else evaluate(Yc4,h)=(Some(panSem.Return v),last)) ->if failed then Yi4p w else Yi9k h w).
{ intros h V(child&r&Stack)w last ex failed Sc Fault.
destruct(Yi91 d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbU en Yhs b ->evaluate(YuG,b)=(None,s) ->Yi9s a s).
{ intros b s R RunW;exact(YiA7 a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(YiAK input ctxt s0 k lower a u en h Yc4 D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
destruct failed.
- exact(YiAL input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
- exact(Yi9m input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.
Lemma YiAW start lower:YA5 start lower ->YiAM start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End QhZ.
Module QcNG.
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
Import BBCall QB4 Qsa QT QU QbF9 QcMm QbS1 Ql9 QbW QaF Qao Qfo QbE Qkg QQ Qbd QJ Qab Qaj QgH QY QN QG QdS Qar.
Import QcMn Qky.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiAX {F}(s z:state 64 F)ev rec op:=exists h value t u last,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\ evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\ Yj z=Yj t/\reached(Yh(Yax op))h Yc4 u/\ qbb s ev rec u/\ evaluate(Yc4,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\Yj t=Yj last.
Theorem YiAY {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(YaY s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YiAX s z ev rec 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(Yg9h s t ev rec(n2w 240)(fun z=>YiAX s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYD _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9H start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYE _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9I start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem YiAZ {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(YaY s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YiAX s z ev rec 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(Yg9h s t ev rec(n2w 245)(fun z=>YiAX s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYD _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9J start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYE _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9K start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
  End QcNG.
Module QpO.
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
Import Qc15 Qc14 QcI QT QaF Q5T Qao QbN QaG QbE QQ Qaq QJ Qab QN QbM Qc10.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbWa Qbvp Qhw QbN QaG Qbz QAt Qa3 Qc10 Qc1l QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import Qkt QbW QDb Qaa Qgz.
Import QY Qac Qc0p Qc16 Qc5.
Local Opaque Yi guestAst.
  Definition YWP(start d s t:S)ev rec tail lower:=Yei s t ev rec/\YfE1(memory t)ev rec tail=true/\ YhNE start d t ev lower/\ exists child fresh kind m,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yjk t fresh ev rec kind m/\Yae t child.
Theorem YiAa(start s d t:S)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yz d ->Yj d=Yj s ->clock t<=clock(snd(evaluate(Yz,d))) ->clock t<=clock s ->YbZ start s -> (forall ev rec tail root stack,YaH s ev rec tail ->YaC s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae s ev ->YWP start d s t ev rec tail lower) ->YbZ start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks&Pl&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaH s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)as(Obs&Parked&Sw&child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&Buf).
destruct(YXf start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfE4 s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,Yo in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
destruct(Sw Diff fresh Ct)as(Cap&Origin&Ready).
pose proof(Origin t eq_refl End)as New.
refine(YhMb start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhOI start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep) (conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(YhN8 d t ev fresh lower old top(proj1(path_mapped _ _ _ _ M Site))_ Cap _ B).
+intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4i start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Site Sub)Low).
+rewrite(f_equal(@globals _ _)Eq:globals d=globals s);exact A.
Qed.
End QpO.
Module QcNH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QPc Qpa Qag Qav QaF Qch QbI Qc7 Qfe Qfj Qdh Qaq QJ QaS QaQ QN Qk5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example generic_floor_checked:check_marks[]Yz=true/\Yg5 Yz=true/\ excludes_site YmI YmR Yz=true/\ List.forallb(YaF YgR6 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiAb {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):code d=Yi ->Y7 d bs tx msg fence first owns ->reached Yz d Ybl s ->w2n bs<=w2n addr ->YaK(w2n addr+8)(globals d) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ YaK(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Above Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached Yz d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
split.
- rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)Yz d Ybl s Code ltac:(vm_compute;reflexivity)Site));exact Bs.
- refine(YnQ Yz d _ Code NoReset YgR6 Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End QcNH.
Module QcNI.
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
Import QZ QT QdZ QaF Qaa QbK Qao QaG QbGu QQ QbFw Qjr QJ Qaj QcNH Qbu QY QaQ QN QG Qk5 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition quiet_path {F}(d s:state 64 F):=exists f h, (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\ reached Yz d(Yh f)h/\ reached(Yh f)h Ybl s.
Definition YiAc {F}(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->Yl t msg 32=Yl s msg 32.
Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->YaK(w2n addr+8)(globals d) ->memory t addr=memory s addr.
Lemma YiAd {F}(d s t:state 64 F):quiet_words d s t ->YiAc d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&TF&FM&Top&Fit&_).
apply(Keep bs tx msg fence first owns R).
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->reached Ybl s(Yh guestFn_frame_start)entry ->mapped entry ->empty_word entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YiQ entry cm ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->Yx t=Yx final -> (forall a,w2n a<scratchStart ->memory entry a=memory s a) ->FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->quiet_words d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp bs tx msg fence first owns Rt addr Above Alloc.
destruct(YiAb d s bs tx msg fence first owns addr DispatchCode Rt(reached_trans _ _ _ _ _ _ AtH Inner)Above Alloc)as(Name&hp&Heap&Bound&High).
change(w2n Yy)with scratchStart in High.
pose proof(Yfcv input ctxt s0 k f h entry child bs hp addr D(reached_trans _ _ _ _ _ _ Site AtH)Kind(reached_trans _ _ _ _ _ _ Inner Start)Act Fr(eq_trans Bs Name) (eq_trans Hp Heap)High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:Ye9 child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yo in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yo in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:YiQ entry(Y8(memory entry)child 112)).
{ change(YiQ entry(theWord(Yl entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final), (YfaC entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QcNI.
Module QcNJ.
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
Import QJL Qbex QEk Qbeu Qbet QbgD QEE Qbg7 Qbg6 QZ QT QiS Qaa Qao Qbj QaG Qah QbJ QQ Qac Qai QJ QaV Qab Qpz QY QN Qdf QG Qk5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiAe(en:S)msg:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybu en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Y0n en en bs tx msg fence first.
Lemma YiAf input ctxt s0 k lower(en entry final:S)child cr cm out msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl en ->lower<=clock(snd(evaluate(Ybl,en))) ->YiAe en msg ->reached Ybl en(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YzI entry child cr cm ->transfer_arguments en entry cm -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->Yl final msg 32=Yl en msg 32.
Proof.
intros D start U P Root Time(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&T&J&Rows)At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:Yys en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready))32(or_introl eq_refl)). }
refine(YgfZ en bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygic en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygfc en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(Ygff en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhw(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y2p input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qbdm Qc0r Qc0s QJm Qbg4 Qbg7 Qbg6 QZ QT Ql3 Qa2 Qgz Qhw QbW Qaa QbK Qao Qjf Qbj QaG Q29 Quc QQ QbM Qjv QgM Qxz Qp2 Qac Qai Qbm Qqp Qjr QJ Qab Qaj Qk6 QY QN QG QwY Qk5 Qae QUa Qar QJL Qc10 Qah Qcl Qju Qc5 QaiZ QbJ Qc1b Qc1V QdS Qbtb QbE QcNI QaF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcNJ Qc2G.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->(Ymv s \/YBk s) ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) -> (YBk s ->YhP3 s t) /\ ((forall root,YBk s ->YiAe s root ->Yl t root 32=Yl s root 32) /\ exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjk t cr ev rec(n2w 1)msg/\ (Yl t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymv s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\ Yl t ev 112=Yl s ev 112/\Yae t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjY ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhMh s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhMk Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7W en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y5E en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:Yjk ready cr ev rec(n2w 1)msg)by(change(Yjk(Yj ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(Yh9f Ybl s ready endcall cr ev rec(n2w 1)msg mark mark2 rv After Mr CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YVt en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygce en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YBk s ->YzI entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(YgiM s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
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
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfRa en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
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
unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
refine(YiAf input ctxt s0 k lower s entry final child cr msg out root D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(YiQ entry msg \/YzI entry child cr msg) /\YF final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yei entry final child cr/\ Yl final child 112=Yl entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiQ entry msg).
{ exact(YdDR site entry msg(w2n msg)Room(N.le_refl _)(YBf site entry Msite Men)HighCell(Qt Quiet)). }
destruct(Ygck input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YgiQ input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i I Ne;unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y7l child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yjk;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yo by lia;lia).
split.
{ unfold Yl;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yl t msg i=Yl site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yo by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdDR site entry msg(w2n msg)Room(N.le_refl _)(YBf site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yo;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yo in E by(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yo in E by lia;lia. }
destruct(YdZX en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yae entry child).
{ refine(Yjs opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YnG in I;apply Above;rewrite Yo by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yee final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhNo input ctxt s0 k entry final child cr out D Hit Men(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yl entry child i=Yl opened child i).
{ intros i I;apply Above;rewrite Yo by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(YiQ entry(theWord(Yl entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(YhNy input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->(Ymv s \/YBk s) ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) -> (forall root,YBk s ->YiAe s root ->Yl t root 32=Yl s root 32) /\ exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjk t cr ev rec(n2w 1)msg/\ (Yl t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymv s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\ Yl t ev 112=Yl s ev 112/\Yae t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.
Lemma YiAg input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->(Ymv s \/YBk s) ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjk t cr ev rec(n2w 1)msg/\ (Yl t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymv s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->YiAc d s t) /\ Yl t ev 112=Yl s ev 112/\Yae t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))as(child&cr&msg&A&C&F&G&H&L&T&Keep&Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(YiAd d s t(Keep Q d Code At Path)).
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qbdm Qbg4 Qbg7 Qbg6 QZ QT Qgz QbW Qaa Qao Qjf QaG QQ QbM Qac Qai Qqp QJ Qab Qaj QY QN QG QwY Qk5 Qc10 Qah Qc5 QdS QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QpO QcNK Qc12 Qc15 Qc11 Qc16 Qbwh QbwO QPc QaF QbwR QCf Qbz.
Import ListNotations.
Theorem YiAh input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Ybl s ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec ->Yae s ev ->Yi5 s ev ->Yei d s ev rec -> (Ymv s \/YBk s) ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yx u=Yx t ->YWP start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Ywc input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(YhFE input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(YhFj input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+destruct A as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia].
+intros i I E;subst a;destruct A as([(j&Small&J)|Hi] &_).
*apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
*rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+refine(YhFH s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+split.
*intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(YhN0 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin&Ready&_).
split;[exact(YhNA d t u ev r lower Eq(YhN9 input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(YhND start d u t r _ _ _ At Run(f_equal fst Eq)Origin)|].
intros child A;refine(YhMy t u child r Eq(Ready child _)).
unfold YF in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
*destruct(YiAg input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L&Link&_&_&_&B).
exists child,cr,(n2w 1),msg.
unfold YF,Yjk,Yl;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(Yee t u child Eq B)))))))).
Qed.
End QcNL.
Module QcNM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOO Qaj QbON Q3q QyV QZ QT QU QlD Qao QaG Qfo QaM QQ QN QCI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiAi {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/exists pm,Yl a ev 112=panSem.Word pm/\ (YfyV ev(pm+n2w 32)%w ->Yl a pm 32=panSem.Word recipient)).
Lemma YiAj {F}(a h en:state 64 F)ev:Yx h=Yx a ->YiAi h en ev ->YiAi a en ev.
Proof.
intros Data;unfold YiAi,Yl;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.
Lemma YiAk {F}(h u en:state 64 F)ev op tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path Yb5 tgt u(Yh(Yax op))h ->YFD u en ->YiAi h en ev.
Proof.
intros Op M Fr Ev Path(sender&recipient&Caller&To&LocalTo&_).
destruct(Yfyg h u ev op tgt Op M Fr Ev Path)as(pm&dest&Ptr&_&Actual&Kind).
unfold Ya in Actual;rewrite LocalTo in Actual;injection Actual as<-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End QcNM.
Module QcNN.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbbx Qbeb Qk5 Qbbv QZ QT Qao QaG Qfo QFI QaM QQ Qjy QJ Qab Qaj Qly QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate Yi.
Import asm.
Definition YiAl {F}(a en:state 64 F)ev:=exists pm,Yl a ev 112=panSem.Word pm/\YgXS en ev pm.
Lemma YiAm {F} op p(a h t en:state 64 F)ev ret: (op=244 \/op=250) ->Yh(Yax op)=p ->mapped h ->YH ev ->YF a ev ->Yx h=Yx a ->evaluate(p,h)=(Some(panSem.Return ret),t) ->reached p h Ybl en ->YiAl a en ev.
Proof.
intros Op<- M Fr Ev Data Run At.
assert(Args:fst(Ylp(Yh(Yax op)))=fst(Ylp(Ypv op)))by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgC nil(Yh(Yax op))=Some(DecCall(strlit "started")One(strlit "generic_call") (fst(Ylp(Yh(Yax op))))QFI.after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YgXZ op _ h t ret eq_refl Op Args Cut M Run)as(pre&actual&mid&flag&post&fin&_&_&Entry&_&Recipient&_).
pose proof(Ygf3 op h en actual Op(proj1 M)At Entry)as<-.
assert(Active:YF h ev)by(unfold YF;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm&Slot&Key).
exists pm;split;[unfold Yl;rewrite<-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End QcNN.
Module QcNO.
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
Import QCT QgL QbgR QdA QFl Qro QZ QT QcQ QiS Qan QaF Qao Qbj QaG QbM Qai QJ Qaj QY QN Qdf QG Qba Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiAn input ctxt s0 k lower(d u entry fin:S)child cr m sender key out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word m ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Ybu entry bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yl entry m 16=panSem.Word sender ->Yl entry m 32=panSem.Word key ->Yct bs tx msg fence first entry sender ->Ycj entry bs tx msg fence first key ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yx u=Yx fin ->Ycj u bs tx msg fence first key/\ (forall i,List.In i[32;152;160] ->Yl u msg i=Yl entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:Yn9 entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold Ygm;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(YgjP entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry fin child cr m sender key out D U P(reached_trans _ _ _ _ _ _ Site At)Body(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ At Run Body)) (N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act Cur Fr Low Gap Ptr Order Fresh(conj Tables Id)Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(YbJ _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(Yci fin u _ _ _ _ _ _ _(Yci entry fin _ _ _ _ _ _(proj1(proj2 Post))K)).
intros owns R;exact(proj1(YgPk fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold Yl;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post))i I).
Qed.
Definition YiAo(entry:S)m key:=Yl entry m 32=panSem.Word key/\ exists bs pl rows n bo arr tx log builder anchor fence first sender,Ybu entry bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\ w2n YG<=w2n bs/\Yl entry m 16=panSem.Word sender/\ Yct bs tx anchor fence first entry sender/\Ycj entry bs tx anchor fence first key.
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
Import QCT QgL QbgR QdA QFl QZ QT QcQ QiS Qan QaF Qao QaG QbM Qai QJ Qaj QN Qdf QG QcNO Qbs Quh Qm2 Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiAp {F}(s:state 64 F)m anchor:=exists bs pl rows n bo arr tx log builder fence first sender key,Ybu s bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Yl s m 16=panSem.Word sender/\Yl s m 32=panSem.Word key/\ (YcG bs sender \/Ycj s bs tx anchor fence first sender) /\Ycj s bs tx anchor fence first key.
Lemma YiAq(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yl entry m off=Yl s m off) ->YiAp s m anchor ->YiAp entry m anchor.
Proof.
intros Frame J Cells(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&key& (R&Ix&Fld&Links) &Log&Mark&Send&Recv&A&B).
pose proof(Ysm s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,Ycj s bs tx anchor fence first k ->Ycj entry bs tx anchor fence first k).
{ intros k K;refine(Yci s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxh s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.
Lemma YiAr input ctxt s0 k lower(d u entry fin:S)child cr m key out anchor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word m ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->YiAp entry m anchor ->Yl entry m 32=panSem.Word key ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yx u=Yx fin -> (exists bs tx fence first,Ycj u bs tx anchor fence first key) /\ Yl u anchor 32=Yl entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&addr&Tables&J&Floor&Sent&Addr&Sender&Key)Read Body End.
rewrite Read in Addr;injection Addr as<-.
pose proof(YiAn input ctxt s0 k lower d u entry fin child cr m sender key out bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K&Words).
split;[|exact(Words 32(or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.
Lemma YiAs(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->YiAp s m anchor ->Yl entry anchor 32=Yl s anchor 32.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&first&_&_& ((h&_&_&_&H&_&_&_&_&_&Fit&Bound&_) &_) &_).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp);unfold Yl;apply Older;rewrite Yo by lia;lia.
Qed.
End QcNP.
Module QzS.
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
Import QgL QwQ QJn QdA Qb3 QbfY Qez QlV QZ Qhh QU QcLI QDt QD4 QAO QcLQ QIQ Qan QaF Qaa Qao Qkg QQ QbM QcN0 Qac Qai QcLV QzQ QJ QcNP QCf QY QN Qkl Qdf QG Qad Qat.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ywv(s:S)(msg:word 64):=exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Ycj s bs tx msg fence first ca/\ Yl s m 16=panSem.Word sender/\Yct bs tx msg fence first s sender/\ Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Lemma YiAt(s:S)m msg:Ya s(strlit "cm")m ->Ywv s msg ->YiAp s m msg.
Proof.
intros Cm(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&sp&fp&Tables&J&Floor&Name&Addr&New&Sent&Read&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.
Lemma YiAu(s:S):Yi9j s<->exists msg,Ywv s msg.
Proof.
split.
- intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg&bs&pl&rows&n&bo&arr&tx&log&builder&I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.
Theorem YiAv bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgM,s)=(None,z) -> (forall a,YC msg 176 a ->memory z a=memory s a) /\ Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Ycj z bs tx msg fence first ca/\Ycb s z bs tx msg fence first/\ Y1i s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4T s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3y input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUG c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:Y1i s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v), (YggL c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (YggL a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi9g input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi46 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(YoH f z bs pl rows n bo arr tx log builder msg fence first ca F Tf(Yci e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Ycb s z bs tx msg fence first).
{ intros owns R.
apply(Ya4 f z _ _ _ _ _ F),N,(Ya4 v e _ _ _ _ _ E),Keep, (Ya4 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya4 s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C), (f_equal memory E:memory e=memory v),(MarkKeep addr C), (f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f), (Yi4K e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yy)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v), (Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
Theorem YiAw msg input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->reached Yz d Yfj z ->Ywv s msg ->Ya s(strlit "kind")(n2w 2) -> (forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->evaluate(YgM,s)=(None,z) ->Yi5 s ev ->Ywv z msg/\Yi5 z ev/\ Yl z msg 32=Yl s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp)Kind Names I Pre Fits.
destruct(YiAv bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words&Tz&Kz&All&Close&Above).
destruct(Yfq s ev rec(proj1(proj1 I)))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
split.
2:{ split;[refine(Yi4d s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound0&_).
pose proof(w2n_lt hp);unfold Yl;apply Words;unfold YC;rewrite Yo by lia;lia. }
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yl;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d Yfj z _ D Root Hit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(Yci s z _ _ _ _ _ _ All R)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact Ms.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End QzS.
Module Q9G.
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
Import QFV QgL QwQ QJn Qyp QKp QHA QGM Qy3 QdA Qb3 Qez QZ QT QU Qky QIV QD4 QAO QIQ QKZ Qxy QbW Qan QaF Qaa Qao Qbj QaG Qah Quh Qm2 Qkg QQ QbM Qac QxL Qai QJ Qab QzS QY Qnl QN Qkl Qdf QG Qae Qba Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YI8 {F}(s:state 64 F)ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,YH ev/\YF s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")sender/\(YcG bs sender \/Ycj s bs tx msg fence first sender) /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "contract_address")ca/\Ycj s bs tx msg fence first ca.
Lemma YiAx(s t:S)ev msg:YI8 s ev msg ->gas_step s t ev ->Y1F s t ->YI8 t ev msg.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Yi5g s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC4 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ymo bs tx msg fence first s t sender Pass Key) (conj _(conj Floor(conj _(YT1 s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Ysm s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Theorem YiAy(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached Yc4 s Yit w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(v,stop) ->Yq7 v ->YH ev ->YaC s ev rec ->Y1i s a ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Ycj a bs tx msg fence first ca ->Yct bs tx msg fence first a sender ->Ywv w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(YggF a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yggf x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9a s w site(proj1 M)Sc Site)as ->.
assert(Keep:Ycb a site bs tx msg fence first).
{ intros owns R.
refine(Yje a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(Yggj a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Yci a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yci a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
Import ListNotations.
Theorem YiAz msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YI8 s ev msg ->YaC s ev rec ->reached Yc4 s Yit w ->evaluate(Yc4,s)=(v,last) ->Yq7 v ->Ywv w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9e s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(YiAx s x ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Ygfy x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoH x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Yct bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9h input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YoH fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yci en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(YiAy s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(Yfq s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4K en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yci fin after _ _ _ _ _ _(Ya4 fin after _ _ _ _ _ Out) (Yci en fin _ _ _ _ _ _ Keep R)).
Qed.
Theorem YiB0 msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YI8 s ev msg ->YaC s ev rec ->reached Yc4 s Yit w ->evaluate(Yc4,s)=(Some(panSem.Return v),last) ->Ywv w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(YiAz msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run(or_introl(ex_intro _ v eq_refl))).
Qed.
  Definition YiB1 {F}(d u:state 64 F)anchor:=forall(second:bool)e h ev rec w last,let handler:=Yh(if second then guestFn_op_create2 else guestFn_op_create)in reached Yz d handler e ->Yj e=Yj d ->reached handler e Yc4 h ->qbb d ev rec h ->reached Yc4 h Yit w ->evaluate(Yc4,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yj u=Yj last ->YI8 h ev anchor.
End Q9G.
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
Import QT QgL QZ QaG QJ QN Qao Q9G.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiB2 {F}(d u:state 64 F) (key:word 64) :=forall anchor,YiB1 d u anchor ->exists bs tx fence first,Ycj u bs tx anchor fence first key.
Definition YiB3 {F}(d u:state 64 F) :=exists child fresh m key,YF u child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\ Yl u fresh 16=panSem.Word(n2w 2) /\Yl u child 112=panSem.Word m/\Yl u fresh 40=panSem.Word m/\Yl u m 32=panSem.Word key/\ w2n child+280<=w2n(m+n2w 32)%w/\YiB2 d u key.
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
Import QPc Qbg4 QZ Qgz QbW QaF QcNL QcNK QbE Qah QpO QQ Qbz Qac Qai Qqp QJ Qaj QCf QY QN QG Qk5 QcNI QcNM QcNN QcNQ QaG QJL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Definition YiB4 {F}(d u:state 64 F)(v:N):=exists en mid child cm,reached Yz d Ybl en/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yx u=Yx mid/\YF u child/\ Yl u child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\ transfer_arguments en u cm/\ (forall ev rec,YF d ev ->FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->Yei d en ev rec/\Yl u ev 112=Yl en ev 112/\ ((v=244 \/v=250) ->YiAc d en u/\YiAl d en ev) /\ (~(v=244 \/v=250) ->YiAi d en ev)).
  Definition YiB5 {F}(d u:state 64 F)(v:N):=forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) -> (Yl u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\YiB3 d u) /\ ((v=240 \/v=245) ->Yl u fresh 16=panSem.Word(n2w 2)) /\ (~(v=240 \/v=245) ->YiB4 d u v).
Theorem YiB6 v input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Ybl s ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec ->Yae s ev ->Yi5 s ev ->Yei d s ev rec -> (Ymv s \/YBk s) ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yx u=Yx t ->~(v=240 \/v=245) ->YaC d ev rec -> ((v=244 \/v=250) ->Ymv s/\quiet_path d s/\YiAl d s ev) -> (~(v=244 \/v=250) ->YiAi d s ev) ->YWP start d d u ev rec tail lower/\YiB5 d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(YiAh input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Ywc input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiAg input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L& (_&_&Tag&_) & (Ptr&Top&Args) &Hold&Parent&B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _(conj _(conj Top(conj _ _)))).
- unfold YF;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold Yl;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,Yl;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E&Old&_) &_).
unfold YF in A,E;rewrite E in A;injection A as<-.
rewrite Old in R;injection R as<-;refine(conj Obs(conj _(conj _ Paid))).
{ unfold Yl;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q&Origin&Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold Yl;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d(proj1(path_mapped _ _ _ _ M Site))Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as<-.
unfold Yl in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End QcNR.
Module Qd0.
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
Import QLW QbSa QaF Qcp FrameIterationWork QbT Qam QTm QN QCW.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiB7:list N:=YfSn++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition copy_bytes:list N:=[60;55;57;62;94;82;83].
Definition Yn5:list N:=[160;161;162;163;164].
Definition Yo9:list N:=[240;241;242;244;245;250].
Definition YiB8:list N:=copy_bytes++Yn5++[85;255]++Yo9.
Definition YiB9(i:N):=negb(List.existsb(N.eqb i)YiB7).
Lemma YiBA:List.filter YiB9 YfT2= [55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Lemma YiBB {F}(s y:state 64 F)j pc(op:word 8):Yr0 s y j ->~YbH s y j ->eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w op)) ->w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->List.In(w2n op)YiB8.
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
assert(Not:~List.In(w2n op)YiB7).
{ unfold YiB7;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter YiB9 YfT2)).
{ apply List.filter_In;split;[rewrite E;exact(YgBk b Out)|].
unfold YiB9;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q&I&EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite YiBA in K.
repeat(destruct K as[H|K];[rewrite<-H;cbn;solve[repeat(first[left;reflexivity|right])]|]).
contradiction.
Qed.
End Qd0.
Module QZe.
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
Import Qsa QaF QbE QQ Qbd Qkg Qao QbW QJ Qab Qaj QT QN QG Qte QaG Qsr Q1C QDt QdA QSp QXn QxL QVg Q3e QhN Qa2 Qkl Qac Qai QbM QY Qqh Qgo Qah Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiBC(s mid en:S)ev:mapped s ->YF s ev ->YH ev ->evaluate(YsC,s)=(None,mid) ->Yj en=Yj mid ->Yi5g s en ev.
Proof.
intros M A Fr Run Eq.
refine(Y4b s mid en ev _(YOM mid en ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(YbN key _(YnJ key)YsC _ s mid _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(YfZG s mid ev None a M A _ Run).
intros i L;apply(Yi5i ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem YiBD input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yhye a u ev rec 71(or_introl eq_refl)Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(YfA bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Yglb Yz a h t ev cm target r(qbb a ev rec)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>YhJ a x y ev rec)_ _ I Body Good).
- intros stmt x y o fuel Check Mx(Bw&Buf)Step Flow.
exact(conj(YOC x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow) (proj2(Ys7 stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiBC h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y4b a h en ev(YOM a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFM ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YC4 h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YHx true en tx target).
{ destruct(Yxg bs tx msg fence first en target(Ymo bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi45 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfq en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya8 _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(Yi41 input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End QZe.
Module Qso.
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
Import BBCall BBCopy QdA QcI QgV QbW QaF Qcp FrameIterationWork Qa4 Qao QbT Qam Qgo Qbq QaR QaH Qkr Qaz QJ QN QCW QG Qap QmJ Qrd.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Local Abbreviation S104:=(state 64 HostMemory.HostMemory).
Definition dispatch_ready(byte:N)(pre:S104->word 64->word 64->Prop)(start:S104)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=byte ->forall ev rec,YaC a ev rec ->YH ev ->w2n rec+104<=w2n ev ->pre a ev rec.
Definition YiBE(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yd7 a bs pl rows n bo arr tx log builder msg fence first/\YcC bs tx msg fence first a ev.
End Qso.
Module QQk.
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
Import QeU Qbc QgS Qjc Qas QT QU Qao QaU Qkg Qte QSG QdD QAe Qyl QQ QWm QRk QeY Qac QjF QoC QJ Qab Qaj QlW QN Qak QN4 QZ Qaa.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Definition YoG {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):= (YH ev/\w2n rec+104<=w2n ev) /\qbb o ev rec x/\ YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ye0 x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiBF {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r base off:YNQ ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t base off=Yl s base off) \/exists u last,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u base off=Yl s base off/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yiz body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yl z base off=Yl s base off).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y4a s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact Safe. }
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YXD body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YhJ o z t ev rec Ft Iz)|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YhJ o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBG {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ev 112=Yl s ev 112) \/exists u last,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ev 112=Yl s ev 112/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Site B.
refine(YiBF body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiBH {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r base off:YNQ ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u base off=Yl s base off/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn2 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdEE(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:Yl z base off=Yl s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(Yfxh s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(YfeH s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(YhJ o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBI {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ev 112=Yl s ev 112/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Site B.
refine(YiBH body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiBJ {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(Yqf o x y ev rec E Ix)|split]].
- exact(YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YUm {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yj y=Yj x ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply YiBJ;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.
Lemma YiBK {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r base off:YNQ ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t base off=Yl s base off) \/exists u last w,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u base off=Yl s base off/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(YiBJ o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:Yl z base off=Yl s base off).
{ refine(reader_invocation body start(fun u=>Yl u base off=Yl s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YUm o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YafD _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YyC s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTP _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YUm o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.
Lemma YiBL {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ev 112=Yl s ev 112) \/exists u last w,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ev 112=Yl s ev 112/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Site B.
refine(YiBK body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
  End QQk.
Module Q5Z.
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
Import Qlk QaD Qas QZ QT QU QCb Qe0 Qcl Qao Qkg Qte QsF QQ Qg7 Qbm Qeh QgT Qab Qbu Qbk QaK QZt QN Qau QaT Qc2 QiF Qx7 Qae Qa8 QcN QSK Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YiBM {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Yb2 s bs tx ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(Yfxv s t o ev rec r hp addr ret Fr N(YcS s ev rec(proj1(proj1 Ix)))M Ev S168 Row Hp Lim Addr Ix Run)as Q.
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
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YLp tab(array_order(table_arrays_at r))(Yc5(table_arrays_at r))addr hp(Yau r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YdEo en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv RMen(or_introl eq_refl)S152(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(Ydcz en fin bs pl rows n bo arr tx log builder msg fence first(Yq r)addr(n2w 1)rv RMen(Yd1 s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(Ycs fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(Yd1 fin t _ _ FrT Ifn).
Qed.
  Theorem YiBN {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->Yb2 s bs tx ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YKz Y08 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKz Y08 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:qbb o ev rec u/\Yam u bs pl rows n bo arr tx log builder msg fence first/\Yb2 u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(YhJ o u t ev rec EndFrame G1)|split]; [exact(Ycs u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(Yd1 u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiBM en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr(YhJ o s en ev rec eq_refl Ix) (Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(Yd1 s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(YhJ o fin u ev rec Inner I1)|split]; [exact(Ycs fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(Yd1 fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End Q5Z.
Module Q3r.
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
Import QeU Qjc Qsa Qas QfX QZ QT QU Qod Qcl Qaa Qao QcV Qah QqO Qgo QaU Qbn QQk Q5Z Qkg Qte Qqh QsF QdD QQ QbM Qff Qac Qai QJ Qeh QgT Qbk QY QaK QkQ QN Qkl Qau QG QcN Qad Qab QGz QYe Qfs QjI.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBO {F}(s t o:state 64 F)ev rec stmt fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap(Bw&Buf)Step Flow.
exact(conj(YOC s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow) (proj2(Ys7 stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.
Lemma YiBP {F}(o s t:state 64 F)ev rec:Yj t=Yj s ->qbb o ev rec s/\Yl s ev 112=Yl o ev 112 ->qbb o ev rec t/\Yl t ev 112=Yl o ev 112.
Proof.
intros Frame(Q&Eq);split;[exact(YhJ o s t ev rec Frame Q)|].
unfold Yl;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBQ {F}(s t o:state 64 F)ev rec stmt fuel r:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yl s ev 112=Yl o ev 112 ->qbb o ev rec t/\Yl t ev 112=Yl o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiBO s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(Y9d s ev rec Fr Gap(proj1(proj1 Q)))as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y4j stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiBR {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxL,s)=(None,t) ->qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yb2 t bs tx/\locals t=locals s/\Yl t ev 112=Yl s ev 112.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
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
destruct(YiBN en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(YhJ o s en ev rec eq_refl Ix) (Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yd1 s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
assert(Slot:Yl t ev 112=Yl s ev 112).
{ unfold Yl;rewrite(f_equal memory Ft:memory t=memory z).
refine(YgES en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(YhJ o z t ev rec Ft I1)|split;[exact(Ycs z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(Yd1 z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.
Theorem YiBS input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yj4(panLang.Seq YxL(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true ->reached QG.entry_call start fb h ->YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->qbb h ev rec t/\Yl t ev 112=Yl h ev 112.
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
destruct(YiBG _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBP h l1 t ev rec F1)].
destruct(YiBI _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBP h l2 l1 ev rec F2).
destruct(YiBL _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBP h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeh(effect_function YcP 2)Yj4=true/\ keeps_local(strlit "addr")Yj4=true/\keeps_local(strlit "c")Yj4=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBQ u3 l3 h ev rec Yj4 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBQ u3 u4 h ev rec Yj4 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YrN Yj4 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm Yj4 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yj4,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(Yj4,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YiBR u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBP h last l3 ev rec Ft).
pose proof(YhJ h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfxw input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Kept:Yl z ev 112=Yl en ev 112).
{ refine(Y5F input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen _ _ U P Body ltac:(lia));rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YiBQ u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhJ h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Q3r.
Module QUh.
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
Import QgR Qjc QbW QaF Qao QaG QbE Qah Q3r QQk Qkg QdD QQ QbM Qbd QeY Qac Qiv Qai QJ QY QN Q1C QKi QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YTH(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,YgF a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak/\ Ye0 a bs pl rows n bo arr tx log builder msg fence first.
Lemma YiBT(a:S)ev rec bs pl rows n bo arr tx log builder msg fence first:YmQ bs pl rows n bo arr tx log builder msg fence first a ->YaC a ev rec ->YlQ a ->YTH a ev rec.
Proof.
intros(e&r&aa&ak&_&_&_&L)St Core.
pose proof L as((E&R&_) &T&_).
pose proof St as((A&B&_) &_).
unfold YF in E,A;rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.
Theorem YiBU input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YTH a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YCg)by(destruct Which as[->| ->];cbn;tauto).
refine(Yhye a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:YoG h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YUm h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(YiBS input ctxt s0 k _ YBy h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia))).
- exact(proj1(YiBS input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QUh.
Module QcNS.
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
Import QeU Qjc Qas QfX QT QU Qod Qan Qaa QcV Qah QqO Qgo QaU Qbn Q3r QQk Qkg Qte QYA QdD QQ QbM Qa9 Qff Qac Qai QJ Qeh QgT QY QN Qkl QG Qad QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Theorem YiBV input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true ->Yeh(effect_function YcP 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yal bs tx ->reached QG.entry_call start fb h ->YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->qbb h ev rec t/\Yl t ev 112=Yl h ev 112.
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
destruct(YiBG _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBP h l1 t ev rec F1)].
destruct(YiBI _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBP h l2 l1 ev rec F2).
destruct(YiBL _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBP h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBQ u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBQ u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YiBR u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBP h last l3 ev rec Ft).
pose proof(YhJ h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi3b input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yd1 u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz&Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBQ u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhJ h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End QcNS.
Module QcNT.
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
Import QbW QVM QaF Qao QbE Qah Qzy QbEy QUh QQk Qkg QcNS QQ QbM Qbd Qac Qai QJ QY QN Q1C QKi QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiBW input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 59)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YTH a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 YCg)by(cbn;tauto).
refine(Yhye a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:YoG h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YUm h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQG input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj1(YiBV input ctxt s0 k _ YAt size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QcNT.
Module Qm9.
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
Import QgR QbSC QgK BBCopy QcI QgV QaF Qcp FrameIterationWork Qa4 QbT Qam QaJ Qcm QUh QtD Qbq QaR QaH Qkr Qiv Qaz QJ Qeh QN QCW QG Qap QmJ Qso Qqi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiBX(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->YlQ(dec_clock x).
Lemma YiBY start lower:YiBX start lower ->Yi8L start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Eop))).
Qed.
Lemma YiBZ start lower byte:Yna start lower ->YiBX start lower -> (byte=49 \/byte=63) ->dispatch_ready byte YTH start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiBT a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yxa(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl) (Yd1(dec_clock x)a _ _ eq_refl I)))).
Qed.
End Qm9.
Module QfE.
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
Import QgR QbSC QgK BBCopy QcI QgV QaF Qcp FrameIterationWork Qa4 QbT Qam QaJ Qcm QUh QtD Qbq QaR QaH Qkr Qiv Qaz QJ Qeh QN QCW QG Qap QmJ Qso Qm9.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YT7(extra:list N)(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->YlQ(dec_clock x).
Lemma YiBa extra start lower:YT7 extra start lower ->YiBX start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror Eop)).
Qed.
Lemma YiBb extra start lower byte:Yna start lower ->YT7 extra start lower ->List.In byte extra ->dispatch_ready byte YTH start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiBT a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypd bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yxa(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl) (Yd1(dec_clock x)a _ _ eq_refl I)))).
Qed.
End QfE.
Module QcNU.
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
Import QjI QgR QeU Qjc QbYM QLN QbYL QN4 QbHy QbYP Qas QfX QZ QT QU Qod Qe0 QbW Qan Qcl QaF Qaa Qao QaG QcV QbE Qah QqO Qgo QaU Qfs Qbn Q3r QQk Qkg Qte QsF QdD QQ QbM Qff Qac Qiv Qai QJ Qeh QgT Qab QRh QRY Qbk QY QaK QN Qkl Qau QKi QG QaT QbC Qad QbI3 QYA QVM QtD Qxx Qay Qzy Qa9 Qbaj.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBc {F}(o s t:state 64 F)ev rec msg:Yj t=Yj s ->qbb o ev rec s/\Yl s msg 32=Yl o msg 32 ->qbb o ev rec t/\Yl t msg 32=Yl o msg 32.
Proof.
intros Frame(Q&Eq);split;[exact(YhJ o s t ev rec Frame Q)|].
unfold Yl;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBd {F}(s t o:state 64 F)ev rec stmt fuel r msg:w2n(msg+n2w 32)%w+8<=scratchStart ->Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yl s msg 32=Yl o msg 32 ->qbb o ev rec t/\Yl t msg 32=Yl o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiBO s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(YWE s ev rec _ Fr Gap(proj1(proj1 Q))Low)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y4j stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiBe {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:mapped s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YzM ck,s)=(None,t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Ygb t tx(YD bs) /\YfW s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct N as(Fr&_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
split.
{ apply(YjJ z t _ _ Ft).
refine(Yfer en z ev bs pl rows n bo arr tx log builder msg fence first _ a(ev+n2w 240)%w c rv Fr(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2 LF))) (YjJ s en _ _ eq_refl(proj1(proj2(proj1 LH))))M Act S168 S152 eq_refl eq_refl Body). }
destruct(YgQK s t en z _ _ eq_refl Ft(YgQM en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgV s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yl s msg 152=Word(Yq item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgQ5 s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
Theorem YiBf input ctxt s0 k fb T chg(ext:bool)h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(panLang.DecCall(if ext then strlit "code" else strlit "a")(YSp ext)(YxJ ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true -> (Yeh(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->Yal bs tx ->reached QG.entry_call start fb h ->YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n YG<=w2n bs ->qbb h ev rec t/\Yl t msg 32=Yl h msg 32.
Proof.
intros D start Shape Ct(Cc&Ka&Kc)Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:YNQ ev(msg+n2w 32)%w).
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
destruct(YiBF _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBc h l1 t ev rec msg F1)].
destruct(YiBH _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBc h l2 l1 ev rec msg F2).
destruct(YiBK _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBc h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBd u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBd u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YiBR u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
destruct(YiBe u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache&Slot5&_).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YxJ ext)=Some([(strlit "addr",One)],(YCm ext,YSp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(YxJ ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yis(YxJ ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBc h last l3 ev rec msg Ft).
pose proof(YhJ h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Visit.
pose proof(Yd1 u5 en _ _ eq_refl Idx5)as Reads.
pose proof(Yi3c input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D Visit U P ltac:(lia)Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(YgUt input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D Visit U P ltac:(lia)Sponge RmEn(YjJ u5 en _ _ eq_refl Cache)Reads Order Kaddr ltac:(rewrite Off;change(w2n Yy)with scratchStart;lia)ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBd u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhJ h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(Yfxw input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(YgQD input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(YiBd u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(YhJ h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
Theorem YiBg input ctxt s0 k lower(a u:S)ev rec op bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YmQ bs pl rows n bo arr tx log builder msg fence first a ->YlQ a ->w2n YG<=w2n bs ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YCg)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(YWE a ev rec _ Fr Gap St Below)as(_&Hand&_).
pose proof(YcS a ev rec St)as Floor0.
refine(YXx Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:YoG h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YUm h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yl t msg 32=Yl h msg 32).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:Yeh(effect_function YcP 2)Yj4=true/\ keeps_local(strlit "addr")Yj4=true/\keeps_local(strlit "c")Yj4=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(YiBf input ctxt s0 k _ YBy Yj4 false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- exact(YiBf input ctxt s0 k _ hash_tail Yj4 false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiBf input ctxt s0 k _ size_tail YAt true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct(conj Cc(conj Ka Kc))Order Site Bh U P Body Good ltac:(lia)Sponge). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
refine(YZm t ev rec _ _ Below Stack _).
unfold Yl in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
Qed.
End QcNU.
Module QcNV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfX QT Ql8 Qao Qbn Q3r Qkg Qte QQ QJ QN QZ Qaa QcNU QN4 Qab QeU Qff.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
  Definition YiBh(ev msg ptr:word 64)off:= (ptr=ev/\off=112) \/ (ptr=msg/\off=32/\w2n(msg+n2w 32)%w+8<=scratchStart).
Lemma YiBi ev msg ptr off:YH ev ->YiBh ev msg ptr off ->YNQ ev(ptr+n2w off)%w.
Proof.
intros(Floor&Top&_)Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> &Low)].
- split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma YiBj {F}(o s t:state 64 F)ev rec ptr off:Yj t=Yj s ->qbb o ev rec s/\Yl s ptr off=Yl o ptr off ->qbb o ev rec t/\Yl t ptr off=Yl o ptr off.
Proof.
intros Frame(Q&Eq);split;[exact(YhJ o s t ev rec Frame Q)|].
unfold Yl;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBk {F}(s t o:state 64 F)ev rec stmt fuel r msg ptr off:YiBh ev msg ptr off ->Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yl s ptr off=Yl o ptr off ->qbb o ev rec t/\Yl t ptr off=Yl o ptr off.
Proof.
intros[(-> & ->)|(-> & -> &Low)].
- exact(YiBQ s t o ev rec stmt fuel r).
- exact(YiBd s t o ev rec stmt fuel r msg Low).
Qed.
End QcNV.
Module QcNW.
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
Import QeU Qbc Qjc QbI4 Qas QU QaU QQk Qkg Qte QSG QAe QQ QRk QeY Qac QoC QJ Qab Qaj QN QN4 QZ Qao QcNV.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBl {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r ptr ofs:YiBh ev msg ptr ofs ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ptr ofs=Yl s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl s ptr ofs/\locals u=locals s|+ (key,w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Watch Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yiz body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yl z ptr ofs=Yl s ptr ofs).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y4a s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(YiBi ev msg ptr ofs Fr Watch). }
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YXD body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YhJ o z t ev rec Ft Iz)|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YyC s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZZ s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y18 s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YTP _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(YhJ o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBm {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r ptr ofs:YiBh ev msg ptr ofs ->arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ptr ofs=Yl s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl s ptr ofs/\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=fun y:state 64 F=>YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b y/\Yl y ptr ofs=Yl s ptr ofs).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx(B&P);split;[exact(YiBJ o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold Yl;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs eq_refl)Entry Body Fl0)as(Qz&Slot).
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
- right;exists(set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YUm o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(YhJ o z t ev rec Ft(proj1(proj2 Qz)))|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.
Theorem YiBn {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:YiBh ev msg ptr ofs ->mapped h ->YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r -> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(YiBi ev msg ptr ofs(proj1(proj1 Bh))Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last).
change(Post t).
assert(Back:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Frame[Done|(u&last&c&A&M&I&Ptr&D&C&E&Eq)].
- left;exact(YiBj h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YiBl _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)as[Done|(u1&l1&v1&S1&M1&B1&P1&L1&R1&F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(YiBH _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&P2&A2&_&R2&F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(YiBl _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)as[Done|(u3&l3&v3&S3&M3&B3&P3&L3&R3&F3)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(YiBl _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)as[Done|(u4&l4&v4&S4&M4&B4&P4&L4&R4&F4)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(YiBl _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)as[Done|(u5&l5&v5&S5&M5&B5&P5&L5&R5&F5)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YiBm _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)as[Done|(u6&l6&v6&S6&M6&B6&P6&L6&R6&F6)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YiBm _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)as[Done|(u7&l7&v7&S7&M7&B7&P7&L7&R7&F7)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YiBm _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)as[Done|(u8&l8&v8&S8&M8&B8&P8&L8&R8&F8)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(YiBK _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)as[Done|(u9&l9&v9&S9&M9&B9&P9&L9&R9&F9)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YiBm _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)as[Done|(u10&l10&v10&S10&M10&B10&P10&L10&R10&F10)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P9))|].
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
End QcNW.
Module QcNX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbHy Qas QZ QT Qp6 QU Qcl Qaa QbE QQk Q5Z Qte QdD Qyl QQ Qeh QgT Qaj Qbk QkQ QN Qkl Qau QcN Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiBo {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:YZ s ->mapped s ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YzM ck,s)=(None,t) ->locals t=locals s/\YZ t/\(forall i,i<280 ->Yl t ev i=Yl s ev i) /\(Yae s ev ->Yae t ev) /\exists aa ak,YoG o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Setup:Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yfq s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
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
pose proof(YyR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YiBN en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(YhJ o s en ev rec eq_refl Ix) (Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yij s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yd1 s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(YhJ o z t ev rec Ft I1)as Jt.
pose proof(Yo0 s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yfee en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(Yo0 z t ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yhl z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QcNX.
Module QcNY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qjc QXU QbHy Qas QfX QZ QU Qaw QcV Qah QqO QaU Qbn QQk Qkg QcNW QcNX QdD QQ QbM Qff Qac Qai QJ Qab Qbk QY QN QG Qar QcNV QcNU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiBp input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:YiBh ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t -> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/YA4(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\YZ u/\ YoG h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u/\ Yl u ptr ofs=Yl h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YiBn h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)as[Done|(u3&l3&c&S3&M3&B3&Ptr3&A3&C3&R3&F3)];[left;exact Done|].
assert(Ch:Yeh(effect_function YcP 2)Yfb=true/\ keeps_local(strlit "addr")Yfb=true/\keeps_local(strlit "acc")Yfb=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;exact(YiBj h l3 t ev rec ptr ofs F3(YiBk u3 l3 h ev rec Yfb 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(YiBk u3 u4 h ev rec Yfb 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4&Ptr4).
pose proof(YrN Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YffM u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGD u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "acc")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YiBo u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGD,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:Yl u5 ptr ofs=Yl u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(YiBe u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End QcNY.
Module QcNZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZ QiH Qaa QbE Qzn QQk Qqh QdH QjZ QQ QhK QJ QN Qds QG Qar QcNV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiBq {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:YiBh ev msg ptr ofs ->let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydc ls rt ->evaluate(Ydc,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YoG o ev rec bs pl rows n bo arr tx log builder msg fence first a b t/\ Yae t ev/\YZ t/\Yl t ptr ofs=Yl x ptr ofs.
Proof.
intros Watch site Cs Root M(N& (Xx&Bf0) & (_&Links) &Handles)Bf Ba Enter Body.
destruct N as(Fe&Gap);pose proof(conj Fe Gap)as N.
destruct(YGO start x t o site ev rec args Ydc ls rt _ Cs Root(conj eq_refl eq_refl)M Fe Gap(conj Xx(conj Bf Ba))Enter Body Logic.I)as(Xt&Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> &Below)];[|exact(Low _ Below)].
unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(YUp x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YzV x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcNZ.
Module QcNa.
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
Import QjI Qxx Qjc Qas QT QU QbI0 QbI1 Qan Qah Qgo Qkg Qte QtD QQ QbM Qa9 Qbd Qac Qai QJ Qeh QgT QY QajV QaK QN Qkl QG Qay Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YiBr input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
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
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YhJ o ex en ev rec eq_refl Ix)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y5F input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(Yfen input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPJ input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QcNa.
Module QcNb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc QXU QbSz Qas QZ QT QU Qod QiH Qan Qaa Qah QaU QQk Qkg QcNY QcNZ Qte QcNa QYA QQ QbM Qa9 Qac Qai QJ Qab Qaj Qbk QY QN QG QdS Qak Qar Qad QcNV Qbaj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiBs input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:YiBh ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->Yal bs tx ->YoG h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/YA4 fb h ev(strlit "warm_after_charge") /\YA4 fb h ev(strlit "ext_code_of") /\ (exists u last,reached fb h YAf u/\mapped u/\qbb h ev rec u/\Yl u ptr ofs=Yl h ptr ofs/\ evaluate(YAf,u)=(r,last) /\Yj t=Yj last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N&_).
destruct N as(Fr&Gap).
destruct(YiBp input ctxt s0 k Ytw h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch D Root Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Ba&Bx&Ptrx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytw in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDS x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YyF x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(YiBq start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By&Bfy&Bay&Ptry).
pose proof(YUm h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaI in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yee y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yiz _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YUm h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&Ien&_& (RMen&Cache&Idx) &_).
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(reached_trans _ _ _ _ _ _ Root In)as HitCode.
destruct(Yi3b input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz&Upper).
assert(Ptrz:Yl z ptr ofs=Yl en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)];[exact Upper|].
exact(proj1(YgUt input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(YiBr input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply Cells.
rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:Yl u5 ptr ofs=Yl h ptr ofs).
{ unfold Yl;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next) (conj(YhJ h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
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
Import Qjc QXU Q8L Qq0 QfX QT Ql8 Qao QbE QbO2 QaU Qbn Qkg Qte QQ Qac Qaq QJ QbD Qaj QN Qkl Qak QZ Qaa QcNV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiBt {F}(x z h:state 64 F)ev rec args p ls rt r msg ptr ofs:YiBh ev msg ptr ofs ->panSem.code x=Yi ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec z/\Yl z ptr ofs=Yl x ptr ofs.
Proof.
intros Watch Cy Fr Gap(Bank&Buf)Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk6 _(YkF 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNz x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yfq x ev rec(proj1 Bank))as(sp&Top&_&Bound).
destruct(proj1(proj1 Bank))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
split.
2:{ unfold Yl;apply W;destruct Watch as[(-> & ->)|(-> & -> &Low)];[right|left;lia].
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YDt h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.
Lemma YiBu {F}(x z h:state 64 F)ev rec r msg ptr ofs:YiBh ev msg ptr ofs ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->Yl x ptr ofs=Yl h ptr ofs -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yae u ev ->copy_span u ev args) ->evaluate(YAf,x)=(r,z) ->Yah r ->qbb h ev rec z/\Yl z ptr ofs=Yl h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y/\Yl y ptr ofs=Yl h ptr ofs).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)by(intros s t E _ _(H&Ptr);split;[exact(Yqf h s t ev rec E H)|unfold Yl;rewrite(f_equal(@fst _ _)E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Ptr)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YiBt u y h ev rec args p ls rt o msg ptr ofs Watch(proj1(path_mapped _ _ _ _ M At))Fr Gap I(Span site args u At Here(proj2 I))Entry Body Flow)as(Q&Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(Yvj copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)(conj B Ptr0)E Lf).
- destruct(Guard _ _(reached_root _ _)(conj B Ptr0)E Logic.I)as(Q&Ptr).
exact(YiBk y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr Gap Q R Lf Ptr).
Qed.
End QcNc.
Module QcNd.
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
Import BBCopy QbT4 QbT5 QbW QaF Qao QbE Qah Qzy QbEy QUh QQk Qkg QcNb QcNc QQ QbM Qbd Qac Qai QJ QY QN Q1C QKi QG.
Import QT QZ QaU QRY QYe Qe0 Qab QdZ Qan QcNV QgR Qiv QRh QdD QeY QaG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiBv input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Yer a ->YgF a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->Ye0 a bs pl rows n bo arr tx log builder msg fence first ->YiBh ev msg ptr ofs ->qbb a ev rec u/\Yl u ptr ofs=Yl a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 YCg)by(cbn;tauto).
assert(Handler:forall h t r,reached Yz a(Yh(YuQ 60))h ->Yj h=Yj a ->evaluate(Yh(YuQ 60),h)=(r,t) ->Yah r ->qbb a ev rec t/\Yl t ptr ofs=Yl a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:YoG h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YUm h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQG input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(YiBs input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm&Code&x&last&Visit&Mx&Ix&Ptr&Tail&Frame)].
- exact Done.
- apply(YiBj h last t ev rec ptr ofs Frame).
destruct(YiBu x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr(Y9J a ev rec M Fr Gap St Pb Ready h E(YgDy h ev(proj1 Mh)Warm Code)x Visit)Tail Good)as(Q&Slot);exact(conj Q Slot). }
destruct Final as(((Stack&Obs) &Buf) &Slot);split.
2:{ unfold Yl;rewrite<-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(Yhye a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:Ye9 ev rec(ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> &Lo)].
- exact(proj1(proj2(Y9d a ev rec Fr Gap St))).
- exact(proj1(proj2(YWE a ev rec _ Fr Gap St Lo))). }
refine(YXx Yz a a u ev rec 60 _ Byte(reached_root _ _)Fetch M Fr Gap(YcS a ev rec St)Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack&Obs) &Buf) &Slot).
unfold Yl in Slot;rewrite<-Slot.
destruct Watch as[(-> & ->)|(-> & -> &Lo)].
+exact(proj2(proj2(Y9d t ev rec Fr Gap Stack))).
+exact(YZm t ev rec _ _ Lo Stack eq_refl).
Qed.
Theorem YiBw input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Yer a ->YTH a ev rec ->qbb a ev rec u/\Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
exact(YiBv input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112 D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_introl(conj eq_refl eq_refl))).
Qed.
Theorem YiBx input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->Yer a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YmQ bs pl rows n bo arr tx log builder msg fence first a ->YlQ a ->w2n YG<=w2n bs ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
exact(proj2(YiBv input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32 D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.
Theorem YiBy input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->Yer a ->YTH a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(YiBw input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
End QcNd.
Module QcNe.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNe.
Module QcNf.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNf.
Module QcNg.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNg.
Module QcNh.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNh.
Module QcNi.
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
Import BBCall BBCopy QgV FrameIterationWork Qa4 Qbq QaR QaH QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNi.
Module QcNj.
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
Import BBCall BBCopy QgV FrameIterationWork Qa4 Qbq QaR QaH QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNj.
Module QgA.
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
Import Qd0 BBCall QbS8 BBCopy Qqa QcI QgV QbS2 QaF Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR QaH Qkr Qaz QCW QG Qap QmJ Qar.
Import QN QJ QbOZ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiBz(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA1 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA5 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)(copy_bytes++Yn5) ->~Yer(dec_clock x) ->YbZ start y.
Definition YiC0(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=Yer s ->exists l,YN9(Yj s)ev rec l.
End QgA.
Module QcNk.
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
Import BBCall BBCopy QgV FrameIterationWork Qa4 Qbq QaR QaH QmJ.
Import QN QJ Qab Qao.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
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
Import BBCall BBCopy QgV FrameIterationWork Qa4 Qbq QaR QaH QmJ.
Import QN QJ Qab Qao.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNm.
Module Qqy.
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
Import Qd0 BBCall QbS8 BBCopy Qqa QcI QgV QbS2 QaF Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR QaH Qkr Qaz QCW QG Qap QmJ Qar.
Import QN QJ Qab QbW Qao QcNR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QbE QpO QbN Qbz Qkg.
Definition YiC1(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA1 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA5 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)Yo9 ->forall ev rec tail root stack,YaH x ev rec tail ->YaC a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae a ev ->qbb a ev rec u \/YWP start a a u ev rec tail lower/\YiB5 a u(w2n op).
End Qqy.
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
Import Qqa QgV QJ QN QG QmJ QcM5 QT Qab QaF QbS2 QcNR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpx QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr QbW Qao.
Import ListNotations.
Import Q2M QJo.
Import QcM6.
Import BBCall QbS8 BBCopy Qqa QcI QgV QbS2 QsT QaF Qcp FrameIterationWork Qa4 QbT Qam QcJk Qbq QaR QaH Qkr Qaz QCW QG Qap QmJ Qar.
Import QN QJ Qab QbW Qao QcK5 QbE QpO QbN Qbz Qkg QcNL QbM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiC2(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA1 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA5 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->forall ev rec tail root stack,YaH x ev rec tail ->YaC a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yae a ev ->qbb a ev rec u \/YWP start a a u ev rec tail lower/\YiB5 a u(w2n op).
End QcNn.
Module QcNo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QgS Qblu QbwX QNz QBj QZ QT QqB Qcl Qaa Qao Qb9 QsY Qqh QAe QQ Qjy QfP Qff Qac QFT Qaq QbD Qaj Qbu QlW Qly QCf QN Qak Qa6.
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
Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.
Theorem YiC3(e:state 64 F)stmt bnd extra special suffix:Yjp special(effect_function bnd 5)suffix=true -> (forall f,bnd f=true ->YsJ f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(YdB Yia f=true \/extra f=true) ->YN site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yni q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yej stmt e Inv q) ->Yej stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(Y1A x z ev Fits);intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Inv T0 _(Yp0 _ _ Inv T0 bnd _ M 5)M special _ _ Check).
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
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(Y1A x z ev Fits);intros i I;unfold Yl.
apply(YeQw x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
subst f;split.
*exact(YkU _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(Ygud x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
*exact(YkU _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site _ args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(Y1A x z ev Fits);intros i I;unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Yni q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(YfxF x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(YhFQ ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj1 Ix))))Body Fl Fits).
Qed.
Theorem YiC4(e y:state 64 F)stmt bnd extra special: (exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\ Yjp special(effect_function bnd 5)suffix=true) -> (forall f,bnd f=true ->YsJ f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(YdB Yia f=true \/extra f=true) ->YN site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yni q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yej stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj1 Seed))as St.
refine(Ygue e y key sh es tail ev rec Entry M Fr St entry_transfer _(YiC3 e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(YkU _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywr _ e ev rec M Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
Theorem YiC5(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,YdB Yia f=true ->YN site f args ->YcR(Ydw(Yh f0))e Inv site f args) ->Entry e ->evaluate(Ydw(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YiC4 e y _ YsJ(fun _=>false)Yni _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End QcNo.
Module QcNp.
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
Import Qblu QbwY QbDv Qsa QZ QT QU QkX QbS2 QbS1 Ql9 QbW QaF Qao Qb9 QbE QFI QbDw Qkg Qqh QcNo QaM QQ Qjy Qbd Qac Qqp QbF3 Qaq QJ QbD Qab Qaj Qly QCf QgH QY QN QG QdS Qar QcNN QcNI.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiC6(start e t:S)f0 ev rec ret: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args) -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(fun x=>rjbL e ev rec x/\Yi5 x ev)site f args) ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymv en/\ rjbL e ev rec en/\Yi5 en ev/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (flag<>ValWord(n2w 1) ->YdO e t ev rec/\Yae t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f0))=fst(Ylp(Ypv op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgC[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f0)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfR2 op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit:rjbL e ev rec pre/\Yi5 pre ev).
{ refine(YiC5 e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgX YgC _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YGO start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhFV start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
destruct Fit as(Ipre&Fpre).
assert(Fen:Yi5 en ev).
{ apply(Y1A pre en ev Fpre);intros;unfold Yl;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(YfxD en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdO e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdO e post ev rec).
{ apply(Ysj e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(YOC post fin e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfR0 en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:Yjo post ev rec).
{ apply(Ytt mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(Ys7 QFI.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)by(unfold Yx;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(Ysj e fin t ev rec Et Ifin)|exact(proj2(Ytt fin t ev rec Et Bfin))].
Qed.
Definition YiC7 {F}(s z:state 64 F)ev rec:=exists en mid,reached Yz s(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Ymv en/\quiet_path s en/\YiAl s en ev/\qbb s ev rec en/\Yi5 en ev/\Yx z=Yx mid.
Theorem YiC8(start s t:S)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY s(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args) -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY s(n2w op)) -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(fun x=>rjbL e ev rec x/\Yi5 x ev)site f args)) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YiC7 s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(YiG Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
apply(Yg9h s t ev rec(n2w op)(fun z=>YiC7 s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(Yg9i op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yj h=Yj(YaY s(n2w op)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YerF _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiC6 start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&Fits&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(YiAm op _ s h t' en ev value Op Fb Mh Fe(proj1(proj1 Sx))MGh HRun Inner). }
split.
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXW _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxM start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcNp.
