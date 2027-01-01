From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0025 ProofBatch0049 ProofBatch0043 ProofBatch0031 ProofBatch0035 ProofBatch0032 ProofBatch0013 ProofBatch0042 ProofBatch0011 ProofBatch0033 ProofBatch0050 ProofBatch0044 ProofBatch0034 ProofBatch0047 ProofBatch0012 ProofBatch0045 ProofBatch0059 ProofBatch0039 ProofBatch0040 ProofBatch0037 ProofBatch0036 ProofBatch0010 ProofBatch0017 ProofBatch0020 ProofBatch0051 ProofBatch0022 ProofBatch0019 ProofBatch0041 ProofBatch0056 ProofBatch0048 ProofBatch0046 ProofBatch0052 ProofBatch0053 ProofBatch0038 ProofBatch0055.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.
Module QafC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import Qkb QQ QT QlK QJ QiN.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnU Qf8 Qa2.
Import Qq9.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSQ QrC Qo4 QQ QaSR Qar QG Qr9 Qvb QaSi QaT0 QaSw Qae Qzz Qan.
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
Import QN QT QU QQ Qbb Qad QaIk QaSj QaSp QaSq QaSn Qae Qcr Qar QnU Qq9 Qr9 QJ Qba QTX QEu QaSi Qan.
Import Parameters.
Import QaT1 QaT8 QaSw Qzz QcC QaW QrC Qq9 QaT0 QaSr QaSQ Qo4 QaTU QaSq QaSp QaSn QlG QJ QG QeL QaSz Qba Qaeu Qa7s Qael Qaev Qaew Qaex.
Local Example first_checks:Ywp gLT gTop/\Ywp gTop gR3/\Ywp gR3 gR2/\Ywp gR2 gR1/\Ywp gR1 gR0/\ Ywp gR0 gFr/\Ywp gFr gMk/\forallb(Yrn mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeM gLT QG.entry_call=[YDU] /\YeM gTop QG.entry_call=[YdK4] /\ YeM gR3 QG.entry_call=[rb3] /\YeM gR2 QG.entry_call=[rb2] /\YeM gR1 QG.entry_call=[rb1] /\ YeM gR0 QG.entry_call=[YbHJ] /\YeM gFr QG.entry_call=[fr_dec] /\YeM gMk QG.entry_call=[FB] /\ YeM sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Ywp mW mS/\Ywp mS mF/\Ywp mF mCh/\Ywp mCh mK/\Ywp mK mR/\Ywp mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeM mS QG.entry_call=[scan_seq] /\YeM mF QG.entry_call=[YdOA] /\ YeM mCh QG.entry_call=[YdO9] /\YeM mK QG.entry_call=[k_dec] /\ YeM mR QG.entry_call=[YhA] /\YeM mL QG.entry_call=[YRk].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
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
Import QN QT QU QQ Qbb Qan Qad QaIk QaT8 QaSw QaSn QlK QnU Qzz Qcr Qar Qae Qr9 Qa8K Qf8 QgE.
Import Parameters.
Import QaTB QaT8 QaSw QaSn QnU Qf8 Qar Qa7s Qzz Qcr QaM QgE.
Import alignment.
Import QaSp QaT8 Qar Qkb QkC QgE.
Import QEu Qo4 Qa2 ProtectedGlobal.
Import QAn QdL QnU Qf8 QlK Qa7s QaM QqZ QaP Qa8K QaSw QaSn Qr9 Qzz Qae Qcr.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qad QiN Qcr QaP Qnj Qar QgE Qf8 Qgb QaX QAn QcC QaW QEu Qan QQ QbL QaT.
Import SourceSemantics.
Import QqZ QnU QaA Qzz QaP Qr9 Qcr Qae.
Import panSem.
Import asm.
Import QaSn Qr9 Qae Qar Qcr QqZ QEu QaSp QaSw QaWR Qzz QaP QT Qh5 Qad QN Qa6 QU QaM QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad Qa2 ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QgE Qa8K Qa7s QnU QiN Qf8 Qq9 Qkb Qhz Qo4 QlK QqZ Qzz QaP Qr9 Qcr Qae.
Import Base.
Import Qzz QaP QaW Qae Qad QN QU Qkb QQ QT QlK QJ QiN QaA.
Import panProps.
Import Qaf QaM.
Import QaTB QiN QgE Qa8K QcV Qaep Qao Qbb QlK Qa6 Qgb.
Import ProtectedGlobal Qf8 Qa2.
Import QQ QaSR Qvb.
Import QaSj Qae Qcr Qar QnU Qr9 QTX QEu QaSi Qan QaT1 QaT8 QaSw Qzz QcC QaW QrC Qq9 QaT0 QaSr QaSQ Qo4 QaTU QaSq QaSp QaSn QlG QG QeL QaSz Qba Qaeu Qa7s Qael QJ Qaev Qaew Qaex Qaf9.
Local Opaque evaluate Yi.
Import Qab QafA QEJ QafB.
  Definition YdPw {F}(s:state 64 F)live kinds:=mapped s/\YZ s/\ Yb6 s Yc1 Yc0 YG/\ exists sp frames hp,Ykm s sp frames/\YLK s hp live kinds/\Y5O s frames hp live kinds.
Definition YdPx {F}(x:state 64 F)hp live kinds node:=mapped x/\YZ x/\ Ya x(strlit "node")node/\YLK x hp live kinds/\live node/\memory x node<>panSem.Word(n2w 0) /\ Yb6 x Yc1 Yc0 YG.
Theorem YdPy {F}(w u:state 64 F)live kinds vnd vk:YdPw w live kinds ->eval(dec_clock w)YdOm=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(Yrf,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Ykm u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YJT u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[Yz0]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[Yz0]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)Ybx=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))Ybx)by exact(YeN Ybx(Yrf,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,Ybx in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(Hp&_&Graph&_);unfold Yn in Hp.
pose proof Pk as(G&Low&Top&Links);cbn[Yz0]in Top.
assert(Top0:Ya(dec_clock w)Ybx fr0)by exact Top.
pose proof(YvM _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YmN(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YmN(kinds n)))by(apply(YvM _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YmN(kinds n))))in Scan.
assert(K:Ya en Ybx fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YmN(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Ykm en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YdPq en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(YdPp en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su&Pu' &_).
destruct(YcfI en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[Yz0]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeN(strlit "nd")(Yrf,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(YdPo u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YhA=true/\ call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YhA=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdPz {F}(w u:state 64 F)live kinds:YdPw w live kinds ->child_run YRk w YRk u ->YdPw u live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Frames)Edge.
destruct(YdON w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdON w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[Yz0]in Top.
unfold Yix,YvF in Eg;cbn[eval]in Eg;unfold Ya,Ybx in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(YdPv(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)as(frames' &ptr&next&Pk' &Pool' &Frames').
destruct dwalk_sponge as(Cs&Cp).
split;[exact(YI _ _ _ _ Run Md)|split;[exact(YbHF(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb6 in*;rewrite(YbN _ _(YbK(strlit "keccak_st")8)YhA Cs(dec_clock w)u _(proj1 Md)Run), (YbN _ _(YbK(strlit "keccak_pad")8)YhA Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem YdQ0 {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YDU s ->exists x,reached QG.entry_call start FB x/\reached FB x YRk s/\ (typed_fill_entry x ->exists h live kinds,loop_inv s h live kinds) /\ (forall hp live kinds node,YdPx x hp live kinds node ->YdPw s live kinds).
Proof.
intros C R.
destruct first_checks as(B1&B2&B3&B4&B5&B6&B7&_);destruct first_sites as(_&S2&S3&S4&S5&S6&S7&S8&_).
pose proof B6 as(Dc0&_);pose proof B7 as(DcF&_).
  destruct(YdOE _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2&x2&R2&E2&M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
  destruct(YdOE _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3&x3&R3&E3&M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
  destruct(YdOE _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4&x4&R4&E4&M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(YdOE _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5&x5&R5&E5&M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(YdOE _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6&x6&R6&E6&M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
  destruct(YdOE _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7&x7&R7&E7&M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YdOp in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(Yb32 gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qaf.YJ _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
  destruct(YdOE _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8&x8&R8&E8' &M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(Yb32 gFr(fun _=>false)DcF _ _ _ _ _ _(Qaf.YJ _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 YRk(set_var(strlit "top")vt x2)).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
exists x8;split;[exact R8|split;[exact At0|split]].
{ intro Entry.
destruct Entry as(h&node&M&Arena&Node& (hp&live&kinds&Pool&Typed&In) &Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(out&dst&sec&HpP&_&_&_&Work&_&_&_&Blocks&Graph&_).
rewrite HpP in Hp;injection Hp as<-.
assert(Floor:w2n YG<=w2n h)by(unfold YgK in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YmN(kinds node))in Tag;subst tg.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,Yz5 in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:YZ za)by(exact(YaBj st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(Yzm(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqL(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y5f entry node hp).
{ apply(YbKu x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:YZ entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(YmN(kinds node)))by(change(memory za node=Word(YmN(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbHA,entry)=(None,x2)).
{ rewrite YdOq;exact(QlG.normal_sequence _ _ _ _ _ E0(QlG.normal_sequence _ _ _ _ _ E8(QlG.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbHB entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycf4 entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Ycet entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(YceH entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:YZ head)by exact(YbHG entry x2 None Me Ae Setup Logic.I).
  assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdOr.
eapply reached_child;[|apply seq_left_run].
change YDU with YDU.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next(fun k K=>Ycer x8 head _ k Cx At K) (YbJ _ _ _ _ At)(QTX.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Y5O head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YKV in*;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Ycfb x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M&Arena&Node&Pool&In&NonHash&Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(HpP&Blocks&Graph&Floor&_);unfold Yn in HpP.
rewrite HpP in Hp;injection Hp as<-.
assert(Floor':w2n YG<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(YdPl _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YmN(kinds node))in Tag;subst tg;clear NonHash.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,Yz5 in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:YZ za)by(exact(YaBj st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(Yzm(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqL(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y5f entry node hp).
{ apply(YbKu x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:YZ entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(YmN(kinds node)))by(change(memory za node=Word(YmN(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbHA,entry)=(None,x2)).
{ rewrite YdOq;exact(QlG.normal_sequence _ _ _ _ _ E0(QlG.normal_sequence _ _ _ _ _ E8(QlG.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbHB entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycf4 entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Ycet entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(YceH entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:YZ head)by exact(YbHG entry x2 None Me Ae Setup Logic.I).
  assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdOr.
eapply reached_child;[|apply seq_left_run].
change YDU with YDU.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(YdPm x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Y5O head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YKV in*;destruct(kinds node);exact Data]]]]. }
split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Ycfb x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem YdQ1 {F}(start:state 64 F):code start=Yi ->forall w,reached QG.entry_call start YRk w ->exists x,reached QG.entry_call start FB x/\reached FB x YRk w/\ (typed_fill_entry x ->exists h live kinds,loop_inv w h live kinds) /\ (forall hp live kinds node,YdPx x hp live kinds node ->YdPw w live kinds).
Proof.
intros C w R;remember YRk as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold YRk in L;discriminate L|subst q].
destruct(classical_dec(p=YRk))as[->|Other].
- destruct(IH eq_refl)as(x&Rx&Lx&Ty&Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+intro T;destruct(Ty T)as(h&live&kinds&I);exists h,live,kinds;exact(loop_inv_step s u h live kinds I Edge).
+intros hp live kinds node WR;exact(YdPz s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(YdOt start s u p C Other Prev Edge)as(-> & ->);exact(YdQ0 start s C Prev).
Qed.
  Definition YdQ2 {F}(x:state 64 F):=exists node hp live kinds,Ya x(strlit "node")node/\ memory x node<>panSem.Word(n2w 0) /\YLK x hp live kinds/\live node.
Theorem YdQ3 {F}(start:state 64 F):code start=Yi ->YdOw start -> (forall x,reached QG.entry_call start FB x ->typed_root_entry x \/YdOu x \/YdQ2 x) ->YdOk QG.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(YdOv start u C R)as(w&vnd&vk&Rw&En&Ek&Sc&Path).
destruct(YdQ1 start C w Rw)as(x&Rx&Lx&Ty&Wi).
destruct(Setup x Rx)as(M&Ar&Lay).
destruct(Cl x Rx)as[(h&node&Nd&T)|[Wt|(node&hp&live&kinds&Nd&Tag&P&In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' &live&kinds&I).
destruct(chain_finish_data w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node&Nd&D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(YdPy w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
Qed.
  Lemma YdQ4 {F}(a b:state 64 F)hp live kinds:Yj a=Yj b ->YLK a hp live kinds ->YLK b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold YLK,Yn,witness_edges,YkY in*;rewrite<-Mem,<-Gl;exact P.
Qed.
End QafC.
Module QafD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QJ QQ QT QN QcE Qb7 Qci QiP QrG Qbr Qaem Qaet Qaeu QjL QmT QbQ Qa6Q QoB.
Open Scope N_scope.
Theorem YdQ5 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->YdOf start.
Proof.
intros M B P u At.
destruct(Yf6 _ M B(Yf7 _(proj1 M)P))as[Prior Saved].
exact(Ymi start u(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
Qed.
Local Opaque Yb0v Yi panSem.evaluate YaN.
Local Lemma YdQ6:YdOG<=YcAV.
Proof. vm_compute;discriminate. Qed.
Theorem YdQ7 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->YdOk QG.entry_call start ->YbY QG.entry_call start(Yh guestFn_mpt_root)YcAX.
Proof.
intros M B P Measured;set(root:=QG.entry_call).
pose proof(YdOj start M(YdQ5 start M B P) (YdOl root start M Measured))as Walk.
pose proof(YdOI root start Walk)as Fill.
assert(Unit:YbY root start(Yh guestFn__node_rlp_fill)YcAV).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _(Fill s r t k At Map Run Fin Work)YdQ6). }
pose proof(Y4w root start Yb0v _ _ _ _ YcAV(Yb11 root start)Yb25 Unit)as Seed.
pose proof(Ypn YRm(fun m=>YhX root start(YaN m)) (Yas3 root start)Yb10 _ Seed)as Env.
exact(Env _ _ _ _ _ Yb27 YcAY).
Qed.
End QafD.
Module QafE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qaq SiteTracker QT QN QU Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEJ.
Definition YdQ8 {F}(start:state 64 F):=forall node h en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en ->lreach(Yh guestFn_compute_state_root)en site caller ->YN site(strlit "mpt_root")args -> ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/ (args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->exists hp live kinds,YLK caller hp live kinds/\live node.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QT QgV QJ QN QG QmJ.
Open Scope N_scope.
End QafE.
Module QafF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP Qd1.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL QY Qd1 Qw7 QaKr QaKn.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdO.
Import QaM Qfm Qzz QcW QaTY QaKn QQ.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,reached QG.entry_call start Yhm row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yol row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhm,row)=(None,t) ->typed_root_handle t h/\Yol t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start Ytl head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yol head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->evaluate(Ytl,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached Ytl head Ytl s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yol s arr mark n ->evaluate(Ytl,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhm,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfF Yhm eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcI0 start(dec_clock s)Yhm M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybf(strlit "m")Yhm eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhm eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhm eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End QafF.
Module QSs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf3 QhW QaTZ QaTY QUt QaKp Qeb QuI QfL Qak QG QJ QeL Qaf QY Qaq SiteTracker QU QT QN Qah Qaw QQ QaO QaKr Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Import QafF QaTj Qd1 QfL.
Definition Y0N {F}(start:state 64 F)(arr:word 64):=forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition YdQ9 {F}(start entry:state 64 F):=exists mark arr n,Y5M entry mark arr n/\(0<n ->Y0N start arr) /\w2n mark<=w2n Yy.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->separated_index_rows start ->Y5M entry mark arr n ->(0<n ->Y0N start arr) ->w2n mark<=w2n Yy ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdPK entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcI4 init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ytz _ _ _ _ Mark)) (Ytz _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yoy st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcI6 start u M(Yac _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark(YcKA u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(Ycg4 entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=separated_index_loop start head caller mark arr n M(Yac _ _ _ D)Rows(reached_trans _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybf(strlit "m")Ytl eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QSs.
Module QSc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaey Qaf1 QcC Qaf Qaq QG SiteTracker QJ Qav QN QT Qey.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:forallb(Yrn builder_shape builder_named)(functions guestAst)=true/\ forallb(YaF(Yip builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QeL Qaf5 QhW Qfm Qae QcH QhO Qad QU.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition YdQA:list(list(exp 64)):= [[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition Y3A:list(list(exp 64)):= [[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:guest_callers(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\ allcalls(strlit "build_mpt_indexed")(Yh guestFn_payload_header)=YdQA/\ allcalls(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Y3A.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)) /\ FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdQB {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->exists body en site caller args ls,reached QG.entry_call start body en/\lreach body en site caller/\YN site(strlit "build_mpt_indexed")args/\ QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One/\entry=set_locals ls(dec_clock caller) /\ ((body=Yh guestFn_payload_header/\In args YdQA) \/ (body=Yh guestFn_execute_block/\In args Y3A)).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Ygi builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YJ _ _ C _ _ Path),builder_decl in L.
destruct(_&&_)%bool in L;[injection L as _<-|discriminate].
destruct(YPl _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Yf2 _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yf2 _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdOy(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 lists_checked)in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B&S);destruct lists_checked as(_&BA&SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite<-BA;exact A].
- rewrite S in Decl;assert(T:pc=Yh guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite<-SA;exact A].
Qed.
Definition YdQC {F}(start caller:state 64 F)args:=exists hdr mark arr n out,extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\ Yn caller mark/\ n<=2^32/\w2n arr+16*n<=w2n mark/\Yol caller arr mark n/\ (0<n ->Yya start hdr arr) /\w2n hdr<=w2n mark/\w2n mark<=w2n Yy/\YcB caller hdr.
Theorem YdQD {F}(start caller:state 64 F)args ls:code caller=Yi ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->YdQC start caller args ->YdPL start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr&mark&arr&n&out&Args&Hp&Bound&Room&Values&Order&Low&Cap&Tab).
destruct(Yoy caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_& ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold Y5M;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End QSc.
Module QafG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU SiteTracker QJ Qaq QY QeL Qey QaNp QQ Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdQE {F} p tail(s caller:state 64 F)site name args:lreach(Seq p tail)s site caller ->YN site name args ->allcalls name p=[] ->exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Inside|Right]];[contradiction| |exact Right].
pose proof(Yf2 _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition YdQF(p:prog 64):=forall F(s caller:state 64 F)q args hdr,mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->exists u,reached p s YcUJ u/\lreach YcUJ u q caller/\mapped u/\ locals u=locals s/\globals u=globals s/\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Local Lemma YdQG:YdQF YcUJ.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma YdQH x p:allcalls(strlit "build_mpt_indexed")x=[] ->YcUK x ->YdQF p ->YdQF(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(YdQE _ _ _ _ _ _ _ Path Call Empty)as(u&Run&Sub).
destruct(Frame F s u hdr(n2w 0)M H Fit Low Run)as(L&G&_).
assert(Hu:Ya u(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F u caller q args hdr(YI _ _ _ _ Run M)Hu Low Fit Sub Call)as(v&Re&Lex&Mv&Lv&Gv&Words).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem YdQI:YdQF YcUI.
Proof.
unfold YcUI;cbn[Ygo Yh guestFn_payload_header body].
repeat first[exact YdQG|apply YdQH;[reflexivity|first[exact YcUL|eapply YcUM;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QafG.
Module QafH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaq QJ SiteTracker QeL Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdQJ {F}(s caller:state 64 F)key tail n hp q args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->exists b,reached p s tail b/\lreach tail b q caller/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w n))) /\ w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yy.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(r&b&Step&Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply Ytz,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt|- _=>destruct(Yoy s _ _ pc ls rt _ _ _[ValWord(n2w n)] (proj1 M)YeA E eq_refl)as(-> & ->)end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _=>destruct(YdX en z(n2w n)val(proj1 M)eq_refl R)as(ptr&Ptr&Room&Limit& -> &Mem&G);pose proof(YI _ _ _ _ R M)as Map end.
change(Yn s ptr)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End QafH.
Module QafI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qaq QJ SiteTracker QeL QY Qad Qae QafG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QafH QaNu QaNp Qef QrD Qdb QUA QZ.
Theorem YdQK {F}(s caller:state 64 F)si pl hp site args:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yn s hp ->8<=w2n hp ->w2n hp<=w2n Yy ->lreach Ygo s site caller ->YN site(strlit "build_mpt_indexed")args ->exists u,reached Ygo s YcUJ u/\lreach YcUJ u site caller/\mapped u/\Ya u(strlit "h")hp/\Ya u(strlit "pl")pl/\ globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 248))) /\ (forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(Yab hp(n2w 248)) /\w2n(Yab hp(n2w 248))<=w2n Yy.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(Yj8(strlit "si")0)YcUV)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Sub)];[contradiction|].
destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YMK _ _ _ _ Read)as(x&X&W).
unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> &_)|(raw&ReadRaw&Tail)];[contradiction|].
destruct(YdQJ(set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s))caller(strlit "h")YcUI 248 hp site args M Ptr Cap eq_refl Tail Here)as(b&First&R&Mb&L&Mem&G&Room&Fit).
assert(H:Ya b(strlit "h")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:Ya b(strlit "pl")pl)by(unfold Ya;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdQI F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(Yab hp(n2w 248)));lia)R Here)as(u&Stores&Lex&Mu&Lu&Gu&Words).
assert(V:exists w,raw=ValWord w)by(exact(Yg4 _ _ _ ReadRaw)).
destruct V as(w& ->).
exists u;split.
{ eapply reached_trans;[|exact Stores];eapply reached_trans;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold Ya in*;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End QafI.
Module QafJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QafG QeL QJ Qaq SiteTracker QT QN QrD Qef QU QaHH QaN QaM QaEf QY QQ Qbe QrL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdQL(p:prog 64):=forall F(s caller:state 64 F)h pl q args,mapped s ->Ya s(strlit "h")h ->Ya s(strlit "pl")pl ->w2n h+248<=dimword 64 ->lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->exists u,reached p s YQI u/\lreach YQI u q caller/\mapped u/\Ya u(strlit "h")h/\Ya u(strlit "pl")pl/\ forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma YdQM:YdQL YQI.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:Yzz(strlit "h")addr=Some off ->off<248 ->YdQL tail ->YdQL(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(YdQE _ _ _ _ _ _ _ R C eq_refl)as(u&S&Rest).
pose proof(proj1(Ybm _ _ _ _ S))as L.
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite L;exact H).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
destruct(Tail F u caller h pl q args(YI _ _ _ _ S M)Hu Pu Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma YdQN k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->YdQL tail ->YdQL(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> &_)|(t&b&Step&Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached(DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply Ytz,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&Look&_);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(YbnX _ _ _ _(dec_clock s)_ _ Look(proj1 M)Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in*end.
assert(Hb:Ya b(strlit "h")h)by(apply Yat;assumption).
assert(Pb:Ya b(strlit "pl")pl)by(apply Yat;assumption).
destruct(Tail F b caller h pl q args(YI _ _ _ _ Call M)Hb Pb Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[exact(reached_trans _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem YdQO:YdQL YcUG.
Proof.
unfold YcUG,byte_tail,marked_tail;cbn[prefix_target Yb9P Ygo Yh guestFn_payload_header body].
repeat first[exact YdQM|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply YdQN;[discriminate|discriminate|]].
Qed.
End QafJ.
Module QafK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QafJ QaNq QafG Qhq Qef Qdc QXo Qbb QaY Qcr QQ QT QN QU QJ Qaq SiteTracker QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdQP {F}(s caller:state 64 F)q args hdr pl tmp oh st pad frontier:mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "pl")pl ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->Yb6 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->lreach(Seq Yb9Q byte_tail)s q caller ->YN q(strlit "build_mpt_indexed")args ->exists pre,reached(Seq Yb9Q byte_tail)s YQI pre/\lreach YQI pre q caller/\mapped pre/\ Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of Path C.
destruct(YdQE _ _ _ _ _ _ _ Path C eq_refl)as(b&Byte&More).
destruct(YF5(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YdQE _ _ _ _ _ _ _ More C eq_refl)as(c&Hash&Rest).
pose proof(YI _ _ _ _ Byte M)as Mb;pose proof(YI _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(Yig _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
assert(Pc:Ya c(strlit "pl")pl)by(unfold Ya;rewrite LocC,LocB;exact P).
destruct(YdQO F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre&At&Lex&Mp&Hp&Pp&Mem).
exists pre;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(YbnI b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QafK.
Module QafL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QafI QafK QafH Qhq QaNu Qef Qcr Qan QQ QT QN QU QJ Qaq SiteTracker QY Qae Qad QhB QcH QaS Qag Qdh Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdQQ {F}(s caller:state 64 F)q args hdr si pl st pad:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yn s hdr ->8<=w2n hdr ->w2n hdr<=w2n Yy ->YcB s hdr ->Yb6 s st pad YG ->lreach Ygo s q caller ->YN q(strlit "build_mpt_indexed")args ->exists pre,reached Ygo s YQI pre/\lreach YQI pre q caller/\mapped pre/\ Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\YaK(w2n hdr)(globals pre) /\YcB pre hdr/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdQK s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)as(u&ToU&Rest&Mu&H&P&G&Old&Room&Fit).
set(oh:=Yab hdr(n2w 248))in*.
assert(Hu:Yn u oh)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YdQJ u caller(strlit "oh")YcUW 32 oh q args Mu Hu Fit eq_refl Rest C)as(d&ToD&Rd&Md&Ld&Memd&Gd&Second&Cap2).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YdQJ d caller(strlit "tmp") (Seq Yb9Q byte_tail)8 tmp q args Md Hd Cap2 eq_refl Rd C)as(e&ToE&Re&Me&Le&Meme&Ge&Third&Cap3).
assert(He:Ya e(strlit "h")hdr)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:Ya e(strlit "pl")pl)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb6 e st pad YG)by(unfold Yb6;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(YdQP e caller q args hdr pl tmp oh st pad YG Me He Pe Te Oe Ke ltac:(pose proof(w2n_lt oh);lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Re C)as(pre&ToPre&Lex&Mp&Hp&Pp&Same).
assert(At:reached Ygo s YQI pre)by(eapply reached_trans;[exact ToU|];eapply reached_trans;[exact ToD|];eapply reached_trans;[exact ToE|exact ToPre]).
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _(conj _ W))))))).
- eapply YcUZ;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact At].
- apply(Yqi s pre hdr hdr Table(N.le_refl _));[| |exact W].
+assert(Key:keeps_key(strlit "bs")Ydx Ygo=true)by(vm_compute;reflexivity).
exact(proj2(Yai _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
+rewrite(proj2 M),(proj2 Mp);reflexivity.
Qed.
End QafL.
Module QafM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QafH Qhq QaNp Qef QQ QT QN QU QJ Qaq SiteTracker QY Qad QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QpZ QaNv QaM QaN QrL Qdc Qbe QafG QeL.
Definition YdQR p:=forall F(s t:state 64 F)site args hdr,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaK(w2n hdr)(globals s) ->lreach p s site t ->YN site(strlit "build_mpt_indexed")args ->exists u,reached p s YcUe u/\lreach YcUe u site t/\ Ya u(strlit "h")hdr/\YaK(w2n hdr)(globals u) /\ forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YdQS:YdQR YcUe.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma YdQT a v q off:Yzz(strlit "h")a=Some off ->off<248 ->YdQR q ->YdQR(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(YdQE _ _ _ _ _ _ _ E C eq_refl)as(z&W&Run).
destruct(Ybm _ _ _ _ W)as(L&G).
destruct(More F z t site args hdr(YI _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run C)as(u&At&End&Hu&Credit&Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcUM a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YdQU k sh e q:k<>strlit "h" ->YdQR q ->YdQR(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> &_)|(r&u&Edge&Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply Ytz,Edge]).
inversion Edge;subst.
destruct(More F(set_var k val s)t site args hdr M(Yat s k val _ hdr Ne H)Fit Floor Run C)as(z&Site&End&Hz&Credit&Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma YdQV k n q:k<>strlit "h" ->n<dimword 64 ->YdQR q ->YdQR(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdQJ s t k q n hp site args M Hp Hi Small E C)as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaK(w2n hdr)(globals b))by(exists(Yab hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z&Site&End&Hz&Cz&Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.
Lemma YdQW name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YdQR q ->YdQR(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YGF(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdQJ s t(strlit name)_ n hp site args M Hp Hi ltac:(lia)E C)as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YdQE _ _ _ _ _ _ _ Run C eq_refl)as(z&Clear&Tail).
destruct(YQv b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yab hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaK(w2n hdr)(globals z))by(exists(Yab hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr(YI _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail C)as(u&Site&End&Hz&Cz&Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YdQX:YdQR YQI.
Proof.
unfold YQI,Qef.copy_tail;cbn[marked_tail prefix_target Ygo Yh guestFn_payload_header body].
repeat first[exact YdQS|eapply YdQT;[reflexivity|vm_compute;reflexivity|]|apply YdQU;[discriminate|]|apply YdQW;[discriminate|vm_compute;reflexivity|]|apply YdQV;[discriminate|vm_compute;reflexivity|]].
Qed.
End QafM.
Module QafN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qef Qcr Qan QQ QT QN QU QJ Qaq SiteTracker QY Qae Qad QcH QaS Qag Qdh Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QafL QiB QafM QaO0 Qak QafG QeL Qij Qac.
Lemma YdQY {F} k sh name xs tail(s caller:state 64 F)site args:name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->exists b ls rt val fin,entry_call s name xs b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\ shape_of val=sh/\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u/\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> &_)|(p&u&E&Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply Ytz,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem YdQZ {F}(s caller:state 64 F)q args hdr si pl st pad:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yn s hdr ->8<=w2n hdr ->w2n hdr<=w2n Yy ->YcB s hdr ->Yb6 s st pad YG ->lreach Ygo s q caller ->YN q(strlit "build_mpt_indexed")args ->exists pre,reached Ygo s indexed_transactions pre/\lreach indexed_transactions pre q caller/\mapped pre/\ Ya pre(strlit "pl")pl/\YaK(w2n hdr)(globals pre) /\YcB pre hdr/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdQQ s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)as(m&ToM&Rest&Mm&H&P&Floor&Tm&Old).
destruct(YdQX F m caller q args hdr Mm H ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia)Floor Rest C)as(en&ToEn&Ren&Hen& (base&Hb&Below&Fit) &Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(YdQY _ _(strlit "block_rlp_length")_ _ _ _ _ _ ltac:(discriminate)Ren C)as(body0&ls&rt&val&fin& (vs&A&Look&_) &Run&Shape&ToGuard&Guard).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(YcV1 st0 fin base _ Me Hb Fit Run)as(Hf&Same)end.
destruct(YdQE _ _ _ _ _ _ _ Guard C eq_refl)as(pre&Pass&Sub).
apply YdMz in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in*end.
assert(Step:reached(Seq reject_size indexed_transactions)pre indexed_transactions pre).
{ destruct(YdQE _ _ _ _ _ _ _ Guard C eq_refl)as(z&Passed&_).
pose proof(YdMz _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached Ygo s indexed_transactions pre).
{ eapply reached_trans;[exact ToM|];eapply reached_trans;[exact ToEn|];rewrite header_size_call.
eapply reached_trans;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj(Ycei s pre si pl M Si Obj At)(conj _(conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(Yqi s pre hdr hdr Table(N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")Ydx Ygo=true)by(vm_compute;reflexivity).
exact(proj2(Yai _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
Qed.
End QafN.
Module QafO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qef Qcr QUA Qan QQ QT QN QU QJ Qaq SiteTracker Qae Qad QcH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QiB QeL Qdb QafN QhL Qey QSc Qfm QhO QhW Qaa QgX QZ.
Import extra.
Local Example transaction_args_unique:allcalls(strlit "build_mpt_indexed")YxK=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma YdQa {F}(pre caller:state 64 F)site:lreach indexed_transactions pre site caller ->YN site(strlit "build_mpt_indexed")YcV5 ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcV5)YxK)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Left|(u&_&Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_&E)|(p&s&Edge&_)];[exact E|inversion Edge].
- pose proof(Yf2 _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem YdQb {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:mapped en ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->Yn en hdr ->w2n hdr<=w2n Yy ->YcB en hdr ->Yb6 en st pad YG ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yol en arr hdr n ->lreach Ygo en site caller ->YN site(strlit "build_mpt_indexed")YcV5 ->entry_call caller(strlit "build_mpt_indexed")YcV5(Yh guestFn_build_mpt_indexed)ls One ->YdQC start caller YcV5.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site(vs&Args&Look&Tick).
destruct(YdQZ en caller site YcV5 hdr si pl st pad M Si Obj Ptr ltac:(lia)Cap Table Layout Lex Site)as(pre&To&Sub&Mp&Pl& (mark&Hp&Grow&Limit) &T&Keep).
pose proof(YdQa pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
assert(Vpre:Yol pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YmO in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yo;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg1 hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[Yj8(strlit "pl")32;Yj8(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Yj8(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Yj8(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yg4 _ _ _ X)as(wx& ->);destruct(Yg4 _ _ _ Y)as(wy& ->).
destruct(YMK _ _ _ _ X)as(px&Px&Ax);destruct(YMK _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yl in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold YcV5;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
Qed.
End QafO.
Module QafP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgr QaX8 Qa7 QJ Qaf QG QgD QaO QcZ Qaj QT QN QU Qdb QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZ6.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->follows_route Ycwr YeH s Yyo h ->YcoS h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YcoX,Ycwr in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg4 _ _ _ ReadN)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(YcoV entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(Ygp _(@YhH F)Y54 eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybf(strlit "si")Y54 eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import SourceSemantics.
Import QaX7 QcH Qan Qae Qad Qfm QhO QaX9.
Theorem YdQc input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->exists hdr si pl arr n,Yn h hdr/\w2n hdr<=w2n Yy/\YcB h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yol h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcTf input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(YcoO input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) &Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqi st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|apply(YcoW st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QafP.
Module QafQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qef Qan QQ QT QN QJ Qaq SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QeL Qac QhL QSc.
Import extra.
Import SourceSemantics.
Import QafO QafP Qip QcC Qav QgD QaW Qaf QG Qah Qaw Qab.
Local Definition YdQd(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition YdQe(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YdQd f|_=>false end.
Local Example header_origins:forallb(Yrn YcUa YdQd)(functions guestAst)=true/\ forallb(YaF(Yip YcUa(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip YcUa(fun _=>false))(fun _=>true)QG.entry_call=true/\ YeM YdQe QG.entry_call=[Yyo].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdQf {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ygo en ->exists h ls rt,reached QG.entry_call start Yyo h/\ QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Ygo ls rt/\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D&Ps&X&Sites).
destruct(Ygi YcUa(fun _=>false)YdQd D Ps _ start en _ C X eq_refl At eq_refl)as(p&h&R&Edge& [Bad|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate|].
unfold YdQd in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YdQe p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc3 YdQe _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_<-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem YdQg input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->lreach Ygo en site caller ->YN site(strlit "build_mpt_indexed")YcV5 ->QJ.entry_call caller(strlit "build_mpt_indexed")YcV5(Yh guestFn_build_mpt_indexed)ls One ->YdQC start caller YcV5.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YcUc start en M(Yac _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _[ValWord si] (YJ _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
eapply(YdQb start _ caller site hdr si pl Yc1 Yc0 arr n ls);first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
Qed.
End QafQ.
Module QafR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QUA QaO QQ QT QN QU QJ Qaq SiteTracker Qae Qad QcH QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QafG QeL QhL Qey QSc QhW.
Import extra.
Import SourceSemantics.
Import QG Qab.
Import lemmas.
Import QaS0 QaSB QaSb Qii QaO QaRz QrD.
Local Opaque evaluate Yi guestAst.
Definition YdQh:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem YdQi {F}(start s caller:state 64 F)site hdr n ls:mapped s ->YaK(w2n hdr)(globals s) ->YcB s hdr ->eval s(Yj8(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->lreach YxK s site caller ->YN site(strlit "build_mpt_indexed")YdQh ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQh(Yh guestFn_build_mpt_indexed)ls One ->YdQC start caller YdQh.
Proof.
intros M(base&Hb&Before&Cap)Table Count Bound Path Here(vs&Args&Look&Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval s(Yj8(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as<-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in*.
destruct(YdQE _ _ _ _ _ _ _ Rest Here eq_refl)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")(n2w n))by reflexivity.
destruct(Yccm en u base(n2w n) (proj1 M)Hb N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(hp:=Yab base((n2w n*n2w 16)+n2w 16)%w)in*.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(i& [= <-] &Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
change(lreach(Seq Ycco YNj)head site caller)in Phase.
destruct(YdQE _ _ _ _ _ _ _ Phase Here eq_refl)as(b&Loop&B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:Yn head hp)by(unfold head,Yn;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya head(strlit "nwd")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(YI _ _ _ _ Alloc M).
assert(Prefix:Ycd7 head base n 0(w2n hp))by(intros j J;lia).
destruct(Yceb head b base hp 0 n Mh Hp Limit ltac:(lia)Array eq_refl Nn ltac:(lia)Bound Prefix Loop)as(top&Ht&TRange&Filled&Keys&Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YdQh)YLA)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> &_)|[At|(z&_&Suffix)]];[contradiction| |exact(False_rect _(Yf2 _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&st&Edge&_)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:Ya b(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "nwd")Ycco eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:YcB b hdr).
{ apply(Yqi s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(YI _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold YdQh in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold YdQh;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(Ycg3 b base top n Filled);[destruct Table as(bs&tab&_&_&Bot&Gap&Fit&_);lia|lia].
Qed.
End QafR.
Module QafS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QG QgD QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZ6.
Import SourceSemantics.
Import QaX7 Qan Qae QhO QafP QaYr Qaa QaYt Qgu.
Theorem YdQj input ctxt s0 k h hdr si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->Yn h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->Yif start si/\ w2n si+96<=w2n pl/\ exists rows count,YLe h(pl+n2w 48)%w rows count/\w2n count<=2^32/\ w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\Yya start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(YcwO input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
unfold Yn in Ptr;rewrite G,Hp in Ptr;injection Ptr as<-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply Yo;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold YLe;rewrite Mem;split;[exact R|rewrite<-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as<-;rewrite F;lia]].
Qed.
Theorem YdQk input ctxt s0 k h hdr si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->Yn h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->exists rows count,YLe h(pl+n2w 48)%w rows count/\w2n count<=2^32/\ w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\Yya start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(YdQj input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End QafS.
Module QVz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qef QQ QT QN QU QJ Qaq SiteTracker Qae Qad QhB QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QiB QeL Qac QiE Qie Qhf QaM QaSK Qax QrD Qfj Qpa Qav QhB.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma YdQl sh args:literal32 sh args=true ->sh=One/\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32(mark:prog 64->bool)key(p:prog 64):bool:=if mark p then false else match p with|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q|DecCall k sh f args q=>if(bool_decide(k=key/\f=strlit "alloc") &&literal32 sh args)%bool then byte_spine_slot mark key q else reaches_alloc32 mark key q|_=>false end.
Lemma YdQm {F} mark target(pre:state 64 F)p s root(start:state 64 F)key low:caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->reached root start p s ->mapped start -> (forall q t,reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->YaK low(globals t)) ->exists dst,Ya pre key dst/\low<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_&&_)%bool eqn:B in Test.
+apply andb_true_iff in B as(Name&Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply YdQl in Lit as(-> & ->).
destruct(Floor q s At)as(dst&Hp&Low&Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yoy s _ _ pc ls rt _ _ _[ValWord(n2w 32)] (proj1 Ms)YeA H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(YdX en mid(n2w 32)v(proj1 Ms)eq_refl H1)as(ptr&Ptr&Room&Limit& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists dst;split;[unfold Ya;rewrite(Yce5 _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(Yab dst(n2w 32)))in Room;lia.
+eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma YdQn {F}(en pre:state 64 F)hdr:mapped en ->Yn en hdr ->w2n hdr<=w2n Yy ->reached Ygo en QiB.indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YWj Yccf Ycci Closed Ygo Spine en pre _(proj1 M)Site eq_refl)as Path.
assert(Test:reaches_alloc32 Yccf(strlit "txr")Ygo=true)by(vm_compute;reflexivity).
apply(YdQm _ _ _ _ _ _ en _ _ Path Test(reached_root _ _)M).
intros q t At;destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnQ Ygo en(w2n hdr) (proj1 M)_ Yccd(proj2(proj2 tx_root_steps))Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End QVz.
Module QafT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QUA Qan QQ QT QN QU QJ SiteTracker Qae Qad QcH QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QiB Qak QeL QhL Qfm QhO QhW.
Import extra.
Import SourceSemantics.
Import Qaf QG Qah Qab QaZ0 QaYt QaUf QaTa QhL Qgv QaY QaRx Qai Qdm QaA.
Local Opaque evaluate Yi guestAst.
Theorem YdQo input ctxt s0 k pre b hdr dst arr(n:N)mark lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")YcV5,pre)=(None,b) ->YaK(w2n hdr)(globals pre) ->YcB pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Yn pre mark ->eval pre(Yj8(strlit "pl")32)=Some(ValWord arr) ->eval pre(Yj8(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->Yya start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yol pre arr mark n ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yya start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YLe pre slot first second ->lower<=clock b ->YaK(w2n hdr)(globals b) /\locals b=locals pre/\YcB b hdr/\YLe b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
split;[exact(Yccb pre b YcV5(w2n hdr)C Floor Call)|].
split;[exact(Yig _ _ _ _ Call)|].
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcV5)YxK pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Yj8(strlit "pl")32;Yj8(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y5M entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Ycfo input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(Ycwl input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QafT.
Module QafU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qef QUA Qan QQ QT QN QU QJ Qaq SiteTracker QY Qae Qad QcH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QeL Qdb Qac QafN QhL Qey QSc Qfm QhO QhW Qaa QgX QZ.
Import extra.
Import SourceSemantics.
Import Qip QG Qah Qaw Qab.
Import lemmas.
Import QafR QafT QVz QaYt QcE Qb7 QaA QrD.
Local Opaque evaluate Yi guestAst.
Import Qey.
Theorem YdQp input ctxt s0 k en caller site hdr si pl arr n rows count ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcB en hdr ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yol en arr hdr n ->YLe en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n YG<=w2n(pl+n2w 48)%w ->w2n(pl+n2w 48)%w+16<=w2n hdr ->Yya start hdr(pl+n2w 48)%w ->lreach Ygo en site caller ->YN site(strlit "build_mpt_indexed")YdQh ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQh(Yh guestFn_build_mpt_indexed)ls One ->Ya caller(strlit "nwd")count/\ YdQC start caller YdQh.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(Yac _ _ _ D)as Base.
destruct(Yf6 start M Base(Yf7 _(proj1 M)Sites))as[Prior Saved].
destruct(YdQZ en caller site YdQh hdr si pl _ _ Me Si Obj Hp ltac:(lia)Cap Tbl(YcUc start en M Base ToEn)R Here)as(pre&To&Sub&Mp&Pl& (mark&Hm&Grow&Limit) &T&Keep).
destruct(YdQn en pre hdr Me Hp Cap To)as(dst&Dest&Low&End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcV5)YxK)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> &_)|[Left|(post&Call&Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> &_)|(p&st&Edge&_)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]).
assert(Vpre:Yol pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YmO in*.
destruct(Ord ltac:(lia))as(L&_);rewrite !Keep by(rewrite Yo;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg1 hdr mark ptr len Grow Range)Nz))). }
assert(P:YLe pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite Yo;pose proof(w2n_lt hdr);lia|rewrite Yo;pose proof(w2n_lt hdr);lia]]. }
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&bindings&rt&val&mid&Args&_).
change(extra.OPT_MMAP(eval pre)[Yj8(strlit "pl")32;Yj8(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Yj8(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Yj8(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yg4 _ _ _ X)as(wx& ->);destruct(Yg4 _ _ _ Y)as(wy& ->).
destruct(YMK _ _ _ _ X)as(px&Px&Ax);destruct(YMK _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yl in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(YdQo input ctxt s0 k pre post hdr dst arr n mark 0(pl+n2w 48)%w rows count D(reached_trans _ _ _ _ _ _ ToEn To)Call ltac:(exists mark;auto)T Dest Low End Hm X Y(fun J=>proj2(Ord J))Bound ltac:(lia)Vpre Prior Saved Order Front Fit P(N.le_0_l _))as(Floor&Loc&Tp& [_ Cnt]).
assert(Seen:eval post(Yj8(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(w&Read&_)];[contradiction|].
change(eval post(Yj8(strlit "pl")56)=Some w)in Read.
destruct(Yg4 _ _ _ Read)as(sw& ->);destruct(YMK _ _ _ _ Read)as(p&Pp&Cell).
unfold Ya in Pp;rewrite Loc,Pl in Pp;injection Pp as<-.
unfold Yl in Cell;rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as<-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval post(Yj8(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(Yjq(strlit "nwd")body st site caller eq_refl Rest)end;reflexivity. }
apply(YdQi start post caller site hdr(w2n count)ls(YI _ _ _ _ Call Mp)Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End QafU.
Module QafV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qef Qan QQ QT QN QU QJ Qaq SiteTracker QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QeL Qac QSc Qaa.
Import extra.
Import SourceSemantics.
Import QafP Qip Qaf QG Qah Qaw Qab QafQ QafR QafU QafS Qb7.
Local Opaque guestAst.
Import Qcv Qgu QaZ5 QcE.
Import lemmas.
Theorem YdQq input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->lreach Ygo en site caller ->YN site(strlit "build_mpt_indexed")YdQh ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQh(Yh guestFn_build_mpt_indexed)ls One -> (exists si pl count(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word count/\ Ya caller(strlit "nwd")count/\w2n count<=2^32/\w2n YG<=w2n(pl+n2w 56)%w/\ w2n(pl+n2w 56)%w+8<=w2n hdr/\Yif start(pl+n2w 56)%w/\ (forall rv fin,evaluate(Ygo,en)=(Some(panSem.Return rv),fin) ->YaK(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\YdQC start caller YdQh.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YcUc start en M(Yac _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdQj input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(Digit&Gap&rows&count&Pair&CountBound&Front&Fit&Order).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _[ValWord si] (YJ _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
destruct(YdQp input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num&Bounds).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Prior Saved].
assert(Eq56:((pl+n2w 48)+n2w 8)%w=(pl+n2w 56)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
split;[|exact Bounds];exists si,pl,count,hdr;split;[reflexivity|split;[exact Obj|split;[rewrite<-Eq56;exact(proj2 Pair)|]]].
split;[exact Num|split;[exact CountBound|split]].
- rewrite<-Eq56,Yo by(pose proof(w2n_lt hdr);lia);lia.
- assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yo;pose proof(w2n_lt hdr);lia).
pose proof Fit as Numeric;rewrite Off48 in Numeric.
assert(Slot:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yo;pose proof(w2n_lt hdr);lia).
split;[rewrite Slot;lia|split].
+intros ws W;specialize(Digit ws W);rewrite Slot;lia.
+intros rv fin Whole;split.
*eapply Ycou;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
*rewrite<-Eq56.
exact(proj2(Ycwq input ctxt s0 k _ fin hdr si pl arr n rv 0(pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole(N.le_0_l _))).
Qed.
Theorem YdQr input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->lreach Ygo en site caller ->YN site(strlit "build_mpt_indexed")YdQh ->QJ.entry_call caller(strlit "build_mpt_indexed")YdQh(Yh guestFn_build_mpt_indexed)ls One ->YdQC start caller YdQh.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(YdQq input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End QafV.
Module QafW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf1 Qaf2 Qaf4 QaTY QaTW QG SiteTracker QJ Qaq Qaf QT QN QU Qaw Qah Qab Qaey QeL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yoy s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QSs QafF QSc QafV QafQ Qaf5 QcE Qb7 QQ.
Definition Y7Q {F}(start:state 64 F):=forall en site caller args ls,reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->In args Y3A ->YdQ9 start(set_locals ls(dec_clock caller)).
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->separated_index_rows start ->Y7Q start ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQB start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdQC start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQg input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdQr input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdQD start c xs ls(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->separated_index_rows start ->Y7Q start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\ (typed_encoding_root fill h node \/exists en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\ lreach(Yh guestFn_compute_state_root)en site caller/\YN site(strlit "mpt_root")args/\ ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\ Yj caller=Yj fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdPI start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Ydb _ _ _ _(YJ _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Ydb _ _ _ _(YJ _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QafW.
Module QafX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf6 Qaeu QG QJ SiteTracker QT QN QU Qab QQ Qaw Qah QcE Qb7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaf1 QafC QafE QafW QafF.
Theorem YdQs input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->separated_index_rows start ->Y7Q start ->YdQ8 start ->YdOk QG.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(Yf6 start M Base(Yf7 _(proj1 M)Pairs))as[Prior Saved].
apply(YdQ3 start(proj1 M)).
{ intros fill At;destruct(YdPM start fill M Base Prior Saved At)as(Map&Arenas&_&Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(mixed_fill_layout_cases input ctxt s0 k fill D Pairs Row Entries At)as(h&node&Node&Non& [Typed|(en&site&caller&args&En&Path&Call&Args&Eq&Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(YdPE start fill(proj1 M)At)as(root&handle&n&_&_&_&_&_&N&_&_&Tag&_&Miss&_&Digest).
unfold Ya in N;rewrite Node in N;injection N as<-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)ltac:(now rewrite Same)ltac:(now rewrite Same))as(hp&live&kinds&Pool&In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(YdQ4 caller fill hp live kinds Eq Pool)In))).
Qed.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QT QgV Qaw Qah Qb7 QQ QJ QN QG QmJ.
Open Scope N_scope.
End QafX.
Module QafY.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTk QaTp QaTZ QaTY Q6T QQc QXf QU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem tracked_publish_full_index_handle `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcIL,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhc t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y2i s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End QafY.
Module QafZ.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qt2 Qw7 QaKr QaOb Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOZ QaKt QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTl QaTn QaTZ Qgh QaTY QaOk QafF QaUe.
Local Opaque guestAst.
Definition separated_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhc s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhc t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @separated_setter_effect YcgA _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb26 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkA;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End QafZ.
Module Qafa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaD QU Qt2 QaTk Qan QaKw QaLo QY9 Qgh QaTZ QbH QaM QQ QaUe QafY QaTp Qaf QuF QJ Qa1 QafZ Qzz QaTr QaTs QHO QEu QG QaU4 QaTY QaUa QgE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKP s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysw,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhc t arr h count.
Theorem separated_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwZ s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKP s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmM h ptr len ->len<>n2w 0 ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->evaluate(YwZ,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhc t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyU Ysw,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym8 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YmN]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIP _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKG start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgG start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgK out<=w2n arr)by(unfold YgK;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC9 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKP(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKF row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End Qafa.
Module Qafb.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafa QafZ QafF QaUc QaUZ QaTk QN Qah Qaw QaOC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem execution_internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):internal_index_insertion start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(framed_tracked_typed_internal_insert_update false start s t h node vp vl arr count(n2w 0)M B At H Old Own Cell Nz Tags Typed P L Range Values Room(N.le_0_l _)I(framed_tracked_typed_extension_rows_closed false start h(n2w 0)arr count M B)Run).
Qed.
Theorem initialized_execution_index_rows input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->separated_index_rows(set_clock k s0).
Proof.
intros D;apply(separated_rows_via_setter input ctxt s0 k D).
apply separated_descriptor_setter.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- exact(Yac _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qafb.
Module Qafc.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qag QJ QN Qa7 QgD Qmz QaS0.
Definition YYQ:=strlit "wd_rlp_slices".
Local Definition YdQt f:=Ydx f&&negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:forallb(entry_ok YYQ YdQt)(functions guestAst)=true/\ keeps_key YYQ YdQt YNj=true/\ keeps_key YYQ YdQt(YbDU Yyo)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdQu {F}(header last resumed caller:state 64 F)r site:code header=Yi ->code resumed=Yi ->evaluate(YNj,header)=(r,last) ->FLOOKUP(globals resumed)YYQ=FLOOKUP(globals last)YYQ ->reached(YbDU Yyo)resumed site caller ->FLOOKUP(globals caller)YYQ=FLOOKUP(globals header)YYQ.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed&Tail&Cont).
rewrite(proj2(Yai _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(Yap _ _ Closed(_,header)C Tail _ _ Run).
Qed.
End Qafc.
Module Qafd.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbg QaZ6 QaW QgD QN QG QaD Qav Qafc QeV Qef Qaf Qg5.
Local Definition YdQv(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:YeM Ycws QG.entry_call=[Yyo] /\ forallb(cut_entry Ycws YdQv(fun _=>true))(functions guestAst)=true/\ Yfu Ycws YdQv(fun _=>true)QG.entry_call=true/\ Yfu Ycws YdQv(fun _=>true)Yo6=false/\ forallb(YaF YdQv YXe)(functions guestAst)=true/\ excludes_site YdQv YXe Ygo=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QfB Qhf QaS0 Qie Qaj.
Local Definition YdQw(p:prog 64):=match p with|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices") |_=>false end.
Local Definition YdQx f:=Ycci f&&negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:forallb(YaF YdQw YdQx)(functions guestAst)=true/\ checked_spine YdQw YdQx Ygo=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdQy {F}(en rows caller h fin:state 64 F)ret site:code en=Yi ->reached Ygo en YNj rows ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->FLOOKUP(globals caller)YYQ=FLOOKUP(globals rows)YYQ.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed&Spine).
pose proof(YWj YdQw YdQx Closed Ygo Spine en rows YNj C At eq_refl)as P.
destruct(evaluate(YNj,rows))as[result last]eqn:E.
destruct(Ysl _ _ _ _ _ P _ _ E)as(t&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
unfold Yx in Same;injection Same as Mem G.
eapply(YdQu rows last(set_var(strlit "hdr")ret(set_locals(locals h)fin))caller _ site);[exact(YJ _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact E| |exact Path].
change(FLOOKUP(globals fin)YYQ=FLOOKUP(globals last)YYQ);rewrite G;reflexivity.
Qed.
Import QBA QdO QaA.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None|_=>None end.
Lemma YdQz {F} mark p target:returned_tail mark p=Some target ->forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;cbn[returned_tail]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;try solve[injection Check as<-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E&_).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(QaA.YdA p1 p2 st fin ret(fun x y v E=>YfF p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E&_).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:returned_tail YdQw Ygo=Some YNj.
Proof. vm_compute;reflexivity. Qed.
Import QbY.
End Qafd.
Module Qafe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbY QJ SiteTracker QaM Qhf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YdR0 {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qafe.
Module Qaff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import QaS Qpa Qfj.
Import QaNr QaM QhL QhB Qef Qac Qhf QiG QaSd Qafd Qdo Qe9 Qc7 QaS0 QU.
Local Definition YdR1(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:prefix_target YdR1[strlit "wr"]Ycdw=Some YxK/\ YD7 Ycdw=true/\ forallb(YaF YdR1 Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdR2 {F}(s t rows:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->reached Ygo s YNj rows ->exists dst arr,Ya rows(strlit "wr")dst/\ FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\ w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yy.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9U _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygo s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnQ Ygo s(w2n hdr) (proj1 M)_ Ycdv Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUO s entry z Ygo(strlit "wr")Ycdw 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).
destruct withdrawal_count_path as(WP&Flow&Obs).
destruct(checked_prefix _ _ _ _ WP Ycdw bound bound fin ret(reached_root _ _)Tail)as(post&last&Path&Slots&E).
assert(W:Ya post(strlit "wr")dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=Yab dst(n2w 32)).
assert(Hp:Yn bound next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(YpQ YdR1 Ycdw bound post YxK(w2n next)Obs(proj1 Mb)Flow(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct(Yced post last next dst ret(path_mapped _ _ _ _ Mb Path)HpPost W E)as(arr&top&count&u&end_&Pub&Phase&Count&Arr&Nwd&Wr&_&Fits&CapTop&_).
assert(U:u=rows).
{ destruct Qafd.withdrawals_spine as(Cl&Sp).
apply(Ycch _ _ Cl Ygo s u rows YNj Sp(proj1 M)eq_refl); [exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in*;lia]].
Qed.
End Qaff.
Module Qafg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QU.
Import Ast.
Import SourceSemantics.
Import QaZ0 QhW QT QJ QG Qai QhO QcH QaS Qan Qfm QgX Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdR3 input ctxt s0 k s t hdr dst lower ret mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y5M s mark arr n ->(0<n ->Yya start hdr arr) -> (0<n ->w2n YG<=w2n arr) ->YaK(w2n hdr)(globals s) ->YcB s hdr ->Ya s(strlit "out")dst -> (w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yol t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_&_&_&_&Room&Values).
destruct(Values j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yo;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=YmO arr j).
{ unfold YmO,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:Yya start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(Ycwk input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia)ltac:(lia) (conj P(eq_ind_r(fun a=>memory s a=Word len)L Len))Alloc Tab Out ltac:(lia)Fit Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qafg.
Module Qafh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafc Qafd QaS0 QafR QafV QSc QbY QQ Qah Qaw Qaf QJ QG SiteTracker QaM Qhf Qb7 QaA QaD Qdm Qii Qef QY QT QN Qan Qae Qad Qfm QhO QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafe Qaff Qafg QafP QafQ QcE QfB QhW QeL Qac Qah Qaw QU.
Theorem YdR4 input ctxt s0 k en rows ret last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->reached Ygo en YNj rows ->evaluate(YNj,rows)=(Some(panSem.Return ret),last) ->exists after hdr mark arr n,reached QG.entry_call start YNj rows/\ FLOOKUP(globals rows)YYQ=Some(ValWord arr) /\ evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQh,rows)=(None,after) /\ reached QG.entry_call start YLA after/\Yn rows mark/\ Ya rows(strlit "nwd")(n2w n) /\ w2n YG<=w2n arr/\ n<=2^32/\w2n arr+16*n<=w2n mark/\Yol after arr mark n/\ (0<n ->Yya start hdr arr) /\YcB rows hdr/\w2n mark<=w2n Yy.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ En)as Ce.
destruct Qafd.withdrawals_spine as(Closed&Spine).
pose proof(YWj _ _ Closed _ Spine en rows YNj Ce Hit eq_refl)as P.
destruct(Ysl _ _ _ _ _ P _ _ Run)as(fin&Whole&Same).
destruct(YdQf start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yn en base)by(rewrite Eq;exact Base).
destruct(YdR2 en fin rows base ret(path_mapped _ _ _ _ M En)BaseEn Cap0 Whole Hit)as(dst&array&Dest&Array&Dlow&Apart&End).
pose proof(YdR0 _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQh).
change(evaluate(Seq call YLA,rows)=(Some(panSem.Return ret),last))in Run.
destruct(YaE call _ rows last ret eq_refl Run)as(mid&Called&_).
destruct(YbM _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yi)by exact(YJ _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")YdQh(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkA _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YLA rows))as CallSite.
destruct(YdQr input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)as(hdr&mark&arr&n&out&A&Hp&Bound&Room&Values&Order&Low&Cap&Table).
assert(ArgVals:arr=array/\out=ValWord dst/\ Ya rows(strlit "nwd")(n2w n)).
{ unfold YdQh in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold Ya;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [->Nwd]].
pose proof(reached_trans _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached QG.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=Yh guestFn_build_mpt_indexed/\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_&&_)%bool;split;congruence. }
destruct B as[-> ->].
destruct(Yoy rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_&EqLs);subst ls.
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Pr Sv].
assert(Front:w2n YG<=w2n array)by(destruct Tab0 as(bs&tab&_&_&Bot&Gap&Fit&_);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold Yol;cbn[set_locals memory].
eapply(YdR3 input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold Y5M;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt Yy);lia.
- exact Body.
- lia.
Qed.
End Qafh.
Module Qafi.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSC QaSI QCq QCB Qan Qdb QaY Qad QaIk.
Import list.
Import QaSO Qae QaSC QaSI QCq QCB Qan Qdb QaY Qad QaIk.
Import Qcr QaM ProtectedGlobal QUA QaA.
Import QaXE QaSP QXo QaP QeZ Qgc.
Theorem YdR5 {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YLm s YRa YTy ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->YcdA s base n(w2n hp) ->w2n YG<=w2n base ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\forall a,Ycdm hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(YceD entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Fit Prefix Run)as(G&W).
exact(conj G W).
Qed.
Theorem YdR6 {F}(s t:state 64 F)dst ret:mapped s ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\forall a,w2n YG<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Fit E.
destruct(YaE(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yig _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Yj8(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbM _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Yj8(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Yj8(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yg4 s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(YbnH s u(Yj8(strlit "pl")64)(Yj8(strlit "pl")72)(loc "bh")_ _ dst n(proj1 M)St Pad Dst Len As Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)Fit Hash(Yja a(memory s a))).
- unfold Yy8,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qafi.
Module Qafj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan Qcr QaP Qaa QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QY QaS Qan QQ QbL QaY QaT Qac.
Import SourceSemantics.
Import QaD.
Local Opaque guestAst Yi evaluate.
Import Qzz Qoa Q1e QJP Qak Qgv Qii QaSg.
Definition after_request_encoding:=match YLA with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qafi QaSP QaXE QaXB QaXC Qcr Qfm QgX Qaa.
Theorem YdR7 {F}(start s t:state 64 F)mark arr nwd rh bh ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YLA s ->YaK(w2n mark)(globals s) ->w2n YG<=w2n arr ->w2n arr+16*nwd<=w2n mark ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->Yol s arr mark nwd ->evaluate(YLA,s)=(Some(panSem.Return ret),t) ->Yol t arr mark nwd.
Proof.
intros M0 Base At(base&Hp&Low&Limit)Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YrJ _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yceg en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Pub.
pose proof(Ycof start u M0 Base Pub)as SG.
pose proof(Ycog start u M0 Base Pub)as Layout.
assert(R:Ya u(strlit "rh")rh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:Ya u(strlit "bh")bh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(YaE(discard "compute_requests_hash" header_request_args)header_final_keccak u fin ret eq_refl Tail)as(y&SHA&Kec).
destruct(YdR5 u y base top n rh mark(path_mapped _ _ _ _ M0 Pub)SG Hz(proj2 Range)eq_refl R Bound Low(proj1 Range)ltac:(pose proof(w2n_lt arr);lia)Pref ltac:(lia)SHA)as(G&Wsha).
assert(By:Ya y(strlit "bh")bh)by(unfold Ya;rewrite(Yig _ _ _ _ SHA);exact B).
assert(Ly:Yb6 y Yc1 Yc0 YG)by(unfold Yb6;rewrite G;exact Layout).
destruct(YdR6 y fin bh ret(YI _ _ _ _ SHA(path_mapped _ _ _ _ M0 Pub))Ly By ltac:(pose proof(w2n_lt arr);lia)Kec)as(_&Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by(try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(Yol fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr&len&P&L&Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];unfold YmO;rewrite Yo by(pose proof(w2n_lt mark);lia);lia.
Qed.
End Qafj.
Module Qafk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav QkC Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import QaS Qpa Qfj.
Import QaNr QaM QhL QhB Qef Qac Qhf QaSd Qafd Qdo Qe9 Qc7 QaS0 QU.
Import Qaff QaXG QcV Qey Qafe SiteTracker.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:prefix_target at_count[Ycom which] (Ycoo which)=Some YxK/\ YD7(Ycoo which)=true/\ forallb(YaF at_count Qc7.writer_family)(functions guestAst)=true/\ returned_tail Qafd.YdQw YxK=Some YNj/\ checked_spine Qafd.YdQw Qafd.YdQx YxK=true/\ keeps_local(Ycom which)YxK&&nobind(Ycom which)YxK=true/\ keeps_local(strlit "wr")YxK&&nobind(strlit "wr")YxK=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem YdR8 {F} which(s t rows:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygo,s)=(Some(panSem.Return ret),t) ->reached Ygo s YNj rows ->exists dst arr,Ya rows(Ycom which)dst/\ FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\ w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yy.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which)as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9U _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygo s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnQ Ygo s(w2n hdr) (proj1 M)_(Ycon which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUO s entry z Ygo(Ycom which) (Ycoo which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).
destruct(digest_count_path which)as(WP&Flow&Obs&RP&Sp0&Keep&KeepWr).
destruct(checked_prefix _ _ _ _ WP(Ycoo which)bound bound fin ret(reached_root _ _)Tail)as(post&last&Path&Slots&E).
assert(W:Ya post(Ycom which)dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=Yab dst(n2w 32)).
assert(Hp:Yn bound next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(YpQ at_count(Ycoo which)bound post YxK(w2n next)Obs(proj1 Mb)Flow(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct Qafd.withdrawals_spine as(Cl&Sp).
assert(Unique:forall u,reached YxK post YNj u ->u=rows).
{ intros u Pub;apply(Ycch _ _ Cl Ygo s u rows YNj Sp(proj1 M)eq_refl); [exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(YdQz _ _ _ RP _ post post last ret(reached_root _ _)E)as(again&fin2&Pub&_).
pose proof(YWj _ _ Cl YxK Sp0 post again YNj(proj1(path_mapped _ _ _ _ Mb Path))Pub eq_refl)as P.
pose proof(YdR0 _ _ _ _ _ P _ _(lr0 _ _))as Lex.
pose proof(Yjq _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(Yjq _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(YdR2 s t rows hdr ret M H Cap Run Hit)as(wd&arr&Wr&Arr&Dlow&Apart&End).
assert(Wpost:Ya post(strlit "wr")wd)by(unfold Ya in*;rewrite<-WrEq;exact Wr).
destruct(Yced post last next wd ret(path_mapped _ _ _ _ Mb Path)HpPost Wpost E)as(arr2&top&count&u&end_&Pub2&_&_&Arr2&_&_&_&Fits&_).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as<-.
exists dst,arr;split;[unfold Ya;rewrite KeyEq;exact W|split;[exact Arr|unfold next in*;lia]].
Qed.
End Qafk.
Module Qafl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafd QaS0 QafR QafV QSc QbY Qaf QJ QG SiteTracker QaM Qhf Qb7 QaA Qdm Qii Qef QT QN Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafe QeL QU QaS Qgu.
Definition YdR9 {F}(start en fin:state 64 F)(n:N):=exists si pl(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\ w2n YG<=w2n(pl+n2w 56)%w/\w2n(pl+n2w 56)%w+8<=w2n hdr/\Yif start(pl+n2w 56)%w/\ YaK(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem YdRA input ctxt s0 k en fin ret rows after n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->reached Ygo en YNj rows ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQh,rows)=(None,after) ->Ya rows(strlit "nwd")(n2w n) ->YdR9 start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ En)as Ce.
destruct Qafd.withdrawals_spine as(Closed&Spine).
pose proof(YWj _ _ Closed _ Spine en rows YNj Ce Hit eq_refl)as P.
pose proof(YdR0 _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQh).
destruct(YbM _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yi)by exact(YJ _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")YdQh(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkA _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YLA rows))as CallSite.
destruct(YdQq input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)as[(si&pl&count&hdr&Si&Obj&Original&Nwd&_&Front&Room&Digit&Kept)_].
unfold Ya in Num,Nwd;rewrite Num in Nwd;injection Nwd as<-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qafl.
Module Qafm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafc Qafd QaS0 QafR QbY QQ Qah Qaw Qaf QJ QG SiteTracker QaM Qhf Qb7 Qii Qef QT QN Qan Qae Qad Qfm QhO QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QafQ QfB QeL Qac Qah Qaw QU Qafh Qafj Qafk Qdo Qc7 QaS QaY Qcv Qgr Qag Qe9 Qaj Qav QafP.
Local Definition YdRB(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:forallb(YaF YdRB Qc7.writer_family)(functions guestAst)=true/\ YD7 YNj=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qafl.
Theorem YdRC input ctxt s0 k en fin ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->exists rows arr n hdr mark,reached Ygo en YNj rows/\ FLOOKUP(globals rows)YYQ=Some(ValWord arr) /\ Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\ w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yy/\ (0<n ->Yya start hdr arr) /\YcB rows hdr/\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaK(w2n mark)(globals fin) /\(Yol fin arr mark n/\ YdR9 start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YdQz _ _ _ Qafd.withdrawals_on_return _ en en fin ret(reached_root _ _)Run)as(rows&last&Hit&E).
destruct(YdR4 input ctxt s0 k en rows ret last D Sites En Hit E)as(after&hdr&mark&arr&n&Rows&Addr&Called&After&Hp&Num&Front&Bound&Room&Values&Order&Table&Cap).
destruct Qafd.withdrawals_spine as(Closed&Spine).
pose proof(YWj _ _ Closed _ Spine en rows YNj(proj1 Me)Hit eq_refl)as P.
destruct(Ysl _ _ _ _ _ P _ _ E)as(z&Whole&Same);rewrite Run in Whole;injection Whole as<-.
unfold Yx in Same;injection Same as Mem G.
destruct(YdQf start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yn en base)by(rewrite Eq;exact Base).
destruct(YdR8 true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh&arr1&R&A1&RhBase&Rlow&_).
destruct(YdR8 false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh&arr2&B&A2&_&Blow&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as<-;injection A2 as<-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YdQh)in*.
assert(FinHeap:YaK(w2n mark)(globals fin)).
{ rewrite G;eapply(Yh2 YNj rows last(w2n mark)ret(YJ _ _(proj1 Me)_ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call YLA,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached YNj rows YLA after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs&Flow).
pose proof(YpQ YdRB YNj rows after YLA(w2n mark)Obs(YJ _ _(proj1 Me)_ _ Hit)Flow(ex_intro _ mark(conj Hp(conj(N.le_refl _)Cap)))Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(Yig _ _ _ _ Called).
assert(Rh:Ya after(strlit "rh")rh)by(unfold Ya;rewrite Local;exact R).
assert(Bh:Ya after(strlit "bh")bh)by(unfold Ya;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs&tab&B0&_&_&Gap&Fit&_).
exists bs;split;[|lia].
rewrite(Yap _ _(proj1 block_pointer_after_init)(Ygo,en)(proj1 Me)eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(YdRA input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold Yol;rewrite Mem;exact(YdR7 start after last mark arr n rh bh ret M(Yac _ _ _ D)After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qafm.
Module Qafn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qgy Qg4 QbH QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeV Qho QaX Q8E.
Local Definition YdRD(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(YaF YdRD YXe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdRE(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),code s=Yi ->reached from s Yo6 sys ->exists t,follows_route ds from s target t/\reached target t Yo6 sys.
Lemma YdRF ds a b target:YdRD(Seq a b)=false ->excludes_site YdRD YXe a=true ->YdRE ds b target ->YdRE(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya5 _ _ _ _ R)as[(Eq&_)|(q&t&Edge&Tail)].
{ assert(M:YdRD Yo6=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaU _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(YfB _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdRG ds key sh f args q target:YXe f=true ->YdRE ds q target ->YdRE(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya5 _ _ _ _ R)as[(Eq&_)|(cmd&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaU _ _ outside_constructor _ _ _ _(YfB _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(YfB _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdRH p:YdRE[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YdRI:YdRE YcqR Yp7 Ysa.
Proof. unfold YcqR;repeat first[apply YdRH|apply YdRF;[reflexivity|vm_compute;reflexivity|]|apply YdRG;[reflexivity|]]. Qed.
Theorem YdRJ:YdRE YcqO Ysa Yny.
Proof. unfold YcqO;repeat first[apply YdRH|apply YdRF;[reflexivity|vm_compute;reflexivity|]|apply YdRG;[reflexivity|]]. Qed.
End Qafn.
Module Qafo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QbH QaP QaS Qad QaD Qcx QeE QaM Qaj QaX QU Qdc Qa2 QaY Q8E QaXZ Qcr QaXY QhT Qac.
Import extra.
Import QY ProtectedGlobal Qan Qho QaXa Qai QBy QaJ.
Import Qafn QaD.
Theorem YdRK {F}(start s sys:state 64 F)(hdr:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yp7 s ->reached Yp7 s Yo6 sys ->YaK(w2n hdr)(globals s) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start Ysa t/\reached Yp7 s Ysa t/\reached Ysa t Yo6 sys/\ YZ t/\YaK(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys(floor&Ptr&Low&Cap)Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YdRI F s sys(proj1 Ms)Sys)as(t&Path&End).
assert(To:reached Yp7 s Ysa t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(YcqZ start s lower M Base Prior Saved At ltac:(pose proof(Yay _ _ _ _ Sys);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(YcqY start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(Ym5 _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl0[seq_second;binding_tail;seq_second;seq_second]YcqT _ _ _ _ _ Ysa s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAC _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb6 b Yc1 Yc0 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa2.YbK(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.YbK(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(YcqQ b u(loc "hdr")(loc "bh")next fp sp Yc1 Yc0 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YcqT YcqS Ysa)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(Ygp _ YcqK _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaI;rewrite Gt;exact Pu|exact Om].
- split.
+exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+exact(conj Si Keep).
Qed.
End Qafo.
Module Qafp.
Import Qan QbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QbH Qb7 QaP QaS QaD Qcx QeE QaM Qaj QcZ QaX Q8E QaXY Qac.
Import extra.
Import QY ProtectedGlobal.
Import Qafn Qho Qbp Qafo QaD Qg5.
Theorem YdRL {F}(start b sys:state 64 F)(hdr:word 64):mapped start ->reached QG.entry_call start Ysa b ->reached Ysa b Yo6 sys ->YZ b ->YaK(w2n hdr)(globals b) ->exists s,reached QG.entry_call start Yny s/\reached Ysa b Yny s/\reached Yny s Yo6 sys/\ YZ s/\YaK(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys(hp&fp&sp&Ptr&Order) (floor&Hp&Low&High);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YdRJ F b sys(proj1 Mb)Sys)as(s&Steps&End).
assert(To:reached Ysa b Yny s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_&U&Slot&Spine&Pure).
pose proof(Ym5 _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl0[seq_second;seq_second;seq_second] (YkZ "validate_header")_ _ _ _ _ Yny b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:YcqD entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(YcqL entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkZ "validate_header")YcqP Yny)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygp no_reads YhH _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaI;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import QcE Qb7.
Import Qai.
Theorem YdRM {F}(start resumed before:state 64 F)(floor:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yo6 before ->YaK(w2n floor)(globals resumed) ->exists v,reached QG.entry_call start Yny v/\reached constructor_tail resumed Yny v/\reached Yny v Yo6 before/\ YZ v/\YaK(w2n floor)(globals v) /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip Yp7)resumed Yo6 before)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(S:reached QG.entry_call start Yp7 resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(YdRK start resumed before floor lower M Base S Tail Heap Pr Sv Cut)as(b&V&ToB&Next&A&H&_&W).
destruct(YdRL start b before floor M V Next A H)as(v&Valid&ToV&Path' &Av&Hv&_&W').
assert(From:reached constructor_tail resumed Yp7 resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.
Theorem YdRN {F}(start resumed before:state 64 F)(floor:word 64):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yo6 before ->YaK(w2n floor)(globals resumed) ->exists v,reached QG.entry_call start Yny v/\reached constructor_tail resumed Yny v/\reached Yny v Yo6 before/\ YZ v/\YaK(w2n floor)(globals v) /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(Yf6 start M Base(Yf7 _(proj1 M)Sites))as[Prior Saved].
exact(YdRM start resumed before floor 0 M Base Prior Saved(N.le_0_l _)At Path Heap).
Qed.
End Qafp.
Module Qafq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdm QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbp Qac Qak Qhf Qan Qar QiR QcS Qim QaA Qafn QaD QaY2 Qeq.
Theorem YdRO input ctxt s0 k v before floor low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yny v ->reached Yny v Yo6 before ->YZ v ->YaK(w2n(floor:word 64))(globals v) -> (exists ws,FLOOKUP(globals v)Yib=Some(ValWord ws) /\w2n ws+640<=low) ->exists env,reached QG.entry_call start YoD env/\reached YoD env Yo6 before/\ YaK(w2n floor)(globals env) /\ forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next(hp&fp&sp&P&O) (top&Hp&Low&High) (ws&W&Region).
rewrite(proj1 P)in Hp;injection Hp as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrH start v M(Yac _ _ _ D)Visit)as Sc.
change(reached(Seq YIV YoD)v Yo6 before)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Qafn.outside_constructor YIV _ _ before(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIV,v)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxR,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in*.
assert(At:reached QG.entry_call start YxR en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Normal)]]. }
destruct(YcrD en mid floor ws hp fp sp rv Ms P O Low Sc(YctE start en ws M At W)Body)as(H&Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.
Theorem YdRP input ctxt s0 k v before floor low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yny v ->reached Yny v Yo6 before ->YZ v ->YaK(w2n(floor:word 64))(globals v) -> (exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->exists env,reached QG.entry_call start YoD env/\reached YoD env Yo6 before/\ YaK(w2n floor)(globals env) /\ forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor(bs&B&Low).
destruct(YcrA input ctxt s0 k v D Visit)as(bb&ws&Bs&W&Room).
rewrite B in Bs;injection Bs as<-.
eapply(YdRO input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qafq.
Module Qafr.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qa7 QQ Qbx QbH QaX QG.
Import SourceSemantics.
Import Qac QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp Qac Qhf QaJ QiM Qia Qbo Qcx QeE Qbx Qda Qafn Qa7 Qh9 QaD QcE Qb7.
Local Example outside_execute_call:forallb(YaF Qafn.YdRD Ydx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdRQ {F}(s t:state 64 F):code s=Yi ->reached Yzy s Yo6 t ->s=t.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(_&Eq)|(child&child_state&E&Rest)];[congruence|].
inversion E;subst.
match goal with A:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(YaU _ _ outside_execute_call _ _ _ _(YfB _ _ _ _ C E)No Rest)as Bad;discriminate Bad.
- pose proof(YaU _ _ outside_execute_call YavK u Yo6 t(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma YdRR:YdRE Ycpc YoD Yzy.
Proof. unfold Ycpc;repeat first[apply YdRH|apply YdRF;[reflexivity|vm_compute;reflexivity|]]. Qed.
Import Qai.
Theorem YdRS {F}(start s before:state 64 F)(floor:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start YoD s ->reached YoD s Yo6 before ->YaK(w2n floor)(globals s) ->YaK(w2n floor)(globals before) /\ forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next(ptr&Ptr&Low&High).
pose proof(Yay _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctI start s lower M Base Prior Saved Site ltac:(lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YdRR _ s before(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdH _ _ _ _ _ Path)as At.
pose proof(YdRQ t before(YJ _ _(proj1 Ms)_ _ At)Rest)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
split.
- rewrite<-(f_equal snd Mg:globals last=globals before);refine(Yps _(YsV _)_(YbJj _) (before_mark(YkZ "execute_block")YoD)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
- intros a Bound;rewrite<-(f_equal fst Mg:memory last=memory before);apply(YcpW s last hp fp sp Ms P O Run);lia.
Qed.
Theorem YdRT {F}(start s before:state 64 F)(floor:word 64):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start YoD s ->reached YoD s Yo6 before ->YaK(w2n floor)(globals s) ->YaK(w2n floor)(globals before) /\ forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(Yf6 start M Base(Yf7 _(proj1 M)Sites))as[Prior Saved].
exact(YdRS start s before floor 0 M Base Prior Saved(N.le_0_l _)Site Next H).
Qed.
End Qafr.
Module Qafs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaD Qafp Qafq Qafr QQ QG QJ Qb7 Qg5 Qan QaS Qah Qaw Qgu QaZ9 QlG QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdRU input ctxt s0 k resumed before(floor slot:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yo6 before ->Yif start slot ->w2n YG<=w2n slot ->w2n slot+8<=w2n floor ->YaK(w2n floor)(globals resumed) ->memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YdRN start resumed before floor M Base Sites At Path Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(Ycwz start v Yny M Base(YHh _ _ D)eq_refl Root)as(ws&HpW&W).
destruct(YdRO input ctxt s0 k v before floor(w2n slot)D Root Next Arenas Floor(ex_intro _ ws(conj W(Digit ws HpW))))as(env&E&Rest&Ae&Words).
destruct(YdRT start env before floor M Base Sites E Rest Ae)as(_&End).
rewrite(End slot Fit),(Words slot(N.le_refl _)Front Fit);apply Earlier;assumption.
Qed.
End Qafs.
Module Qaft.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QG QgD QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZ6.
Import SourceSemantics.
Import QaX7 Qan Qah QafP QaYr Qaa Qgu Qd1.
Lemma YdRV input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->Ya h(strlit "si")si ->memory h si=Word pl ->w2n YG<=w2n si/\ w2n si+96<=w2n pl/\Yif start si/\ (forall x,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(YcwO input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as<-;lia.
Qed.
Import QaZ5 Qef QaS QQ Qac Qaw QafP QafQ QeL Qcv Qb7 QcE QU.
Import extra.
Theorem YdRW input ctxt s0 k en fin ret si0 pl0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ygo en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->exists(hdr:word 64),Yif start si0/\w2n YG<=w2n si0/\w2n si0+16<=w2n hdr/\ YaK(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _[ValWord si] (YJ _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdRV input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&Digit&Keys).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply Ycou;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(Ycwq input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values(conj Obj Other)Front ltac:(lia) (or_intror Keys)Prior Saved Run(N.le_0_l _))).
Qed.
Import Qaff QaS0 QafS Qafc.
Theorem YdRX input ctxt s0 k en fin ret rows si0 pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->reached Ygo en YNj rows ->FLOOKUP(globals rows)YYQ=Some(ValWord arr0) ->w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdQc input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
destruct(YdQk input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr&count&_&_&_&Fit&_).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdR2 _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&a&_&Published&Before&Apart&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as<-.
rewrite Yo in Fit by(pose proof(w2n_lt hdr);lia).
rewrite Yo by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End Qaft.
Module Qafu.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbg QaZ6 QaW QgD QN QG QaD Qav Qak Qef Qaf Qg5 Qbp.
Import extra.
Import Qafd QeL.
Theorem YdRY {F}(start caller:state 64 F):code start=Yi ->reached QG.entry_call start Yo6 caller ->exists h en ret fin,reached QG.entry_call start Yyo h/\ reached QG.entry_call start Ygo en/\ evaluate(Ygo,en)=(Some(panSem.Return ret),fin) /\ reached QG.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\ reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))Yo6 caller/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct Qafd.header_before_execute as(Unique&Closed&Good&Bad&Outside&Safe).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad At)as(q&h&Mark&H&Path).
pose proof(Yc3 Ycws _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h Yo6 caller)in Path.
destruct(Ya5 _ _ _ _ Path)as[(BadEq&_)|(q&b&Edge&Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
pose proof(YaU _ _ Outside Ygo(set_locals ls(dec_clock h))Yo6 caller Ch Safe Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as<-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yoy h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_& ->);reflexivity.
Qed.
Import Qdc QU QbY.
Lemma YdRZ {F}(s block:state 64 F)si:code s=Yi ->child_run Yo6 s Yi8 block ->Ya s(strlit "si")si ->Ya block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Look&Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(Yoy _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_& ->);reflexivity.
Qed.
End Qafu.
Module Qafv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh9 Qafn QbH Qbp QeL Qafr QeV QJ Qav QaD QcV Qg5 QN QT QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition YdRa(p:prog 64):=forall F(s caller:state 64 F),code s=Yi ->reached p s Yo6 caller ->FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma YdRb p q:excludes_site Qafn.YdRD YXe p=true ->keeps_local(strlit "si")p=true ->YdRa q ->YdRa(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaU _ _ Qafn.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(YfB _ _ _ _ C E)Tail);exact(YeN _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma YdRc key sh f args q:YXe f=true ->key<>strlit "si" ->YdRa q ->YdRa(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Qafn.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaU _ _ Qafn.outside_constructor _ _ _ _(YfB _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(YfB _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->YdRa q ->YdRa(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(YfB _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YdRd:YdRa constructor_tail.
Proof.
assert(Stop:YdRa Yzy)by(intros F s caller C Path;rewrite(YdRQ s caller C Path);reflexivity).
repeat first[exact Stop|apply YdRb;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply YdRc;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End Qafv.
Module Qafw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QcC Qav QbY Qc9 QaD QaX QaXL Qafd Qafm QG Qb7 QhO Qfm QcH QaS Qan Qaf Qg5 QY Qah Qef QaS0 Qafc.
Import SourceSemantics.
Import Qafs Qaft Qafu Qafv.
Lemma YdRe {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yi8 en ->exists u,reached QG.entry_call start Yo6 u/\child_run Yo6 u Yi8 en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygi YcpX Ymt YcpY Decl Parents QG.entry_call start en Yi8(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU YcpZ(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycpa p args Actual Good)as(-> & ->).
exists u;exact(conj At Edge).
Qed.
Theorem YdRf input ctxt s0 k block site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->reached Yi8 block site caller ->exists resumed before rows arr n hdr mark,reached QG.entry_call start constructor_tail resumed/\ reached constructor_tail resumed Yo6 before/\ reached Yo6 before site caller/\ FLOOKUP(globals caller)YYQ=Some(ValWord arr) /\ Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\ w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yy/\ reached QG.entry_call start YNj rows/\(0<n ->Yya start hdr arr) /\ YcB rows hdr/\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaK(w2n mark)(globals resumed) /\Yol resumed arr mark n/\ child_run Yo6 before Yi8 block/\ (exists en si pl,reached QG.entry_call start Ygo en/\Ya en(strlit "si")si/\ memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdRe start block M At)as(before&A&Edge).
destruct(YdRY start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdRC input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)YYQ=FLOOKUP(globals rows)YYQ)by(exact(YdQy en rows caller h fin ret site(YJ _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdRU input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdRW input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdRU input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdRd _ resumed before(YJ _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdRZ before block si(YJ _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdRX input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(reached_trans _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End Qafw.
Module Qafx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QbY QaD QaX QG Qb7 QhO Qfm QaS Qan Qaf Qg5 Qah Qaw Qef QaS0 Qafc.
Import SourceSemantics.
Import Qafp Qafq Qafr QcS Qaa Qag Qdh QgX QMb Qbg QaW Qd1.
Theorem YdRg input ctxt s0 k resumed before arr(mark:word 64)n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yo6 before ->w2n YG<=w2n arr ->w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->YaK(w2n mark)(globals resumed) ->Yol resumed arr mark n -> (forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaK(w2n mark)(globals before) /\ Yol before arr mark n.
Proof.
intros D start Sites At Path Front Room(bs&B&Low)Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YdRN start resumed before mark M Base Sites At Path Alloc)as(v&V&From&Next&Arenas&Av&Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)constructor_tail resumed _ v(YJ _ _(proj1 M)_ _ At)eq_refl From));exact B. }
destruct(YdRP input ctxt s0 k v before mark(w2n arr)D V Next Arenas Av(ex_intro _ bs(conj Bv Low)))as(env&E&Rest&Ae&We).
destruct(YdRT start env before mark M Base Sites E Rest Ae)as(A&W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad V)as(q&st&Q&R&T).
pose proof(Yc3 Yea _ _ _ _(proj1 M)R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVY input ctxt s0 k st _ v D R T)as(kk&bb&KR&BR&Order).
fold start in KR;rewrite K in KR;injection KR as<-;rewrite Bv in BR;injection BR as<-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr&len&P&L&R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yo;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(YmO arr j)=w2n arr+(16*j+8))by(unfold YmO;apply Yo;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import Qafw.
Theorem YdRh input ctxt s0 k block site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->reached Yi8 block site caller ->exists rows arr n hdr mark,reached QG.entry_call start YNj rows/\ FLOOKUP(globals caller)YYQ=Some(ValWord arr) /\ Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\ w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yy/\(0<n ->Yya start hdr arr) /\ (forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaK(w2n mark)(globals block) /\Yol block arr mark n/\ (exists en si pl,reached QG.entry_call start Ygo en/\Ya en(strlit "si")si/\ memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(YdRf input ctxt s0 k block site caller D Sites At Path)as(resumed&before&rows&arr&n&hdr&mark&A&To&_&Ptr&Count&Bound&Front&Room&Cap&Hit&Order&_&Bs&Alloc&Values&Edge&Source).
destruct(YdRg input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key&Heap&Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End Qafx.
Module Qafy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcb QiI QaY3 QhF QaP QaS QQ Qam QJ SiteTracker QeL Qdz Qaa QT QN QY Qaq Qey ProtectedGlobal QaN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YdRi(p:prog 64):=forall F(s caller:state 64 F)target args bo frame,mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaK(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->lreach p s target caller ->YN target(strlit "build_mpt_indexed")args ->exists t,reached p s Yv1 t/\lreach Yv1 t target caller/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaK(w2n bo+88)(globals t) /\holds frame(memory t).
Lemma YdRj off val q:off<88 ->YdRi q ->YdRi(Seq(Store(YfH(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&W&Right)]];[contradiction| |].
{ exact(False_rect _(Yf2 _ _ _ _ _ _ Left Here)). }
destruct(Ybm _ _ _ _ W)as(_&G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h&_&Hi&_);apply Yo;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(YbCJ frame bo(memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(Ys6 s u(YfH(strlit "bo")off)val(bo+n2w off)%w(w2n bo)M(YdJ s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame(YI _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below Keep Right Here)as(t&R&Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.
Lemma YdRk kind key sh args q:YPp kind<>strlit "build_mpt_indexed" ->YdRi q ->YdRi(DecCall key sh(YPp kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(a&u&Edge&Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(Ytz _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:QJ.entry_call _ _ _ _ _ _|- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(YctM kind _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor Fits Held Run)as(Floor' &Held').
pose proof(YctO kind _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
pose proof(YI _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in*end.
destruct(Next F resume caller target xs bo frame Map(eq_trans B Bo)Floor' Below Held' Tail Here)as(t&R&Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.
Theorem YdRl:YdRi YsO.
Proof.
assert(Stop:YdRi Yv1).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply YdRj;[vm_compute;reflexivity|]|apply(YdRk BlockAllocate);[discriminate|]|apply(YdRk BlockList);[discriminate|]].
Qed.
End Qafy.
Module Qafz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcb QiI QaY3 QaP QaS QQ QJ SiteTracker QeL QT QN QY Qad Qaq Qey ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafy Qac QbY QY QG QPK Qci QcE Qb7 QaXK QaZD Qar QrD.
Import SourceSemantics Parameters.
Lemma YdRm {F}(en caller:state 64 F)target args:lreach Yi8 en target caller ->YN target(strlit "build_mpt_indexed")args ->exists s,reached Yi8 en Yas s/\lreach Yas s target caller/\ memory s=memory en/\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&t&E&Rest)];[contradiction|].
pose proof(Ytz _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> &_)|(q&s&E2&More)];[contradiction|].
pose proof(Ytz _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.
Theorem YdRn {F}(start en caller:state 64 F)target args(mark:word 64)frame:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start Yi8 en ->lreach Yi8 en target caller ->YN target(strlit "build_mpt_indexed")args ->YaK(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->exists t bo,reached Yi8 en Yv1 t/\lreach Yv1 t target caller/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo/\YaK(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(YdRm _ _ _ _ Path Here)as(s&Out&Rest&Mem&G).
pose proof(reached_trans _ _ _ _ _ _ At Out)as Begin.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Sites))as(Stand&Pair).
assert(Arenas:YZ s).
{ refine(Yli Yim start s Yas 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(a&Alloc&R1)]];[contradiction|exact(False_rect _(Yf2 _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(u&Clear&R2)]];[contradiction|exact(False_rect _(Yf2 _ _ _ _ _ _ Left Here))|].
destruct Floor as(h&H&Lo&Cap);rewrite<-G in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YcxB s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_&_&Keep).
assert(Fu:holds frame(memory u))by(eapply(YbCJ frame mark(memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YI _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(YcpM a u bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Clear)).
assert(Au:YaK(w2n bo+88)(globals u))by(rewrite Gu;exists(Yab bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(YdRl F u caller target args bo frame(YI _ _ _ _ Clear Ma)ltac:(rewrite Gu;exact Bo)Au ltac:(intros x X;specialize(Below x X);lia)Fu R2 Here)as(t&R&T&B&Fl&Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply reached_trans;[exact Out|];eapply reached_trans;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End Qafz.
Module Qag0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiI QaY3 QaP QaS QQ QJ SiteTracker QeL QT QN Qak Qaq Qey ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb8 Qfw QaA Qag Qfl Qac QG Qb7 QcE.
Import SourceSemantics Parameters.
Theorem YdRo {F}(start s caller:state 64 F)target args bo frame:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start Yv1 s ->lreach Yv1 s target caller ->YN target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaK(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->exists t,reached Yv1 s YaO t/\lreach YaO t target caller/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaK(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(Yf6 _ M Base(Yf7 _(proj1 M)Sites))as(Prior&Saved).
destruct(Yctf start s 0 M Base Prior Saved At(N.le_0_l _))as(hp&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h&H&Low&High);rewrite(proj1 P)in H;injection H as<-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&R1)]];[contradiction|exact(False_rect _(Yf2 _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(t&Skip&R2)]];[contradiction|exact(False_rect _(Yf2 _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Visit:reached Yv1 s YaO u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ycte entry mid hp rv Ms(proj1 P)(proj1 O)High(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&_&Lo&_&Space&_&_&Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(Yap _ YT8 _(Yh guestFn_bal_init,entry) (proj1 Ms)_ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(YbCJ frame bo(memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qag0.
Module QUB.
Import Base Classical.
Import words.
Import panSem.
Import QaP Qgh Qfm QgX Qaa.
Open Scope N_scope.
Definition Y9X(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count/\(a=(arr+n2w(16*j))%w \/a=YmO arr j);holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr/\ m(YmO arr j)=Word len/\YmM h ptr len/\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr&len&P&L&R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.
Theorem YdRp {F}(s t:state 64 F)arr h i ptr len:w2n arr+16*(i+1)<=w2n h ->Yol s arr h i ->YmM h ptr len ->len<>n2w 0 ->memory t(arr+n2w(16*i))%w=Word ptr ->memory t(YmO arr i)=Word len -> (forall a,a<>(arr+n2w(16*i))%w ->a<>YmO arr i ->memory t a=memory s a) ->Yol t arr h(i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=YmO arr i).
assert(W:YvZ written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:YiA(cells(Y9X arr h i))written).
{ intros a(j&J& [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold YmO in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(Y5J(Y9X arr h i)written(memory s)(memory t)W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End QUB.
Module Qag1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafx Qafz Qag0 Qb8 QUB QaP Qaa QgX Qafc Qd1 QY QJ Qaq SiteTracker QbY Qb7 QQ QG QaS Qah Qaw QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qey Qdb Qef QrD QZ QY.
Import lemmas.
Lemma YdRq {F}(en caller:state 64 F)site args si pl:Ya en(strlit "si")si ->memory en si=Word pl ->lreach Yi8 en site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Rest)];[contradiction|].
destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YMK _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Si in X;injection X as<-.
unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(Yjq(strlit "pl")body st site caller eq_refl Rest)end;reflexivity.
Qed.
Definition YdRr pl arr mark n:=YbCH(Yja(pl+n2w 56)%w(Word(n2w n))) (Y9X arr mark n).
Theorem YdRs input ctxt s0 k block site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->exists t bo pl arr n mark,reached Yi8 block YaO t/\lreach YaO t site caller/\ Ya caller(strlit "pl")pl/\FLOOKUP(globals caller)YYQ=Some(ValWord arr) /\ n<=2^32/\w2n(pl+n2w 56)%w+8<=w2n arr/\w2n arr+16*n<=w2n mark/\ w2n mark<=w2n bo/\ (forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaK(w2n bo+88)(globals t) /\ owned_below(YdRr pl arr mark n)mark/\ holds(YdRr pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(YdRh input ctxt s0 k block site caller D Sites At(Yaa _ _ _ _ Path))as(rows&arr&n&hdr&mark&Hit&Ptr&Count&Bound&Front&Room&Cap&Order&Key&Alloc&Values&en&si&pl&_&_&_&_&Cnt&Si&Obj&Fits).
pose proof(YdRq block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(frame:=YdRr pl arr mark n).
assert(Geometry:forall a,cells(Y9X arr mark n)a ->w2n arr<=w2n a/\w2n a+8<=w2n mark).
{ intros a(j&J& [->| ->]);unfold YmO;rewrite Yo by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YdRn start block caller site args mark frame M(Yac _ _ _ D)Sites At Path Here Alloc Below Held)as(mid&bo&Reach&Tail&Bo&Before&Fl&F).
destruct(YdRo start mid caller site args bo frame M(Yac _ _ _ D)Sites(reached_trans _ _ _ _ _ _ At Reach)Tail Here Bo Fl ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t&Next&To&Bt&Ft&V).
exists t,bo,pl,arr,n,mark;split;[exact(reached_trans _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End Qag1.
Module Qag2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaP QJ SiteTracker QbY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 Qe9 Qav QeL QT.
Local Definition YdRt(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:forallb(YaF YdRt writer_family)(functions guestAst)=true/\ YD7 YaO=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdRu {A B}(f:A->option B)x y z a b vs:f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End Qag2.
Module QUV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SiteTracker QeL QJ Qaq QT QnM Qey QY.
Fixpoint prefix_before_calls(depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=match depth with|O=>Some p|S n=>match p with|Dec _ _ _ q=>prefix_before_calls n name q|DecCall _ _ f _ q=>if bool_decide(f=name)then None else prefix_before_calls n name q|Seq a b=>match allcalls name a with[]=>prefix_before_calls n name b|_=>None end|_=>None end end.
Lemma YdRv {F} depth name p q(s u:state 64 F)target args:prefix_before_calls depth name p=Some q ->lreach p s target u ->YN target name args ->exists mid,reached p s q mid/\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)];[contradiction|].
pose proof(Ytz _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
*pose proof(Yf2 _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
*destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
*destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
*pose proof(Ytz _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.
Example receipt_binding_before_builders:prefix_before_calls 6(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Some Yul.
Proof. reflexivity. Qed.
End QUV.
Module Qag3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qde Qaq QeL Qdc QaY QN SiteTracker QJ QU.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)Yi8 with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition YdRw:=binding "rroot".
Definition Yxr:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition YdRx key size next:=DecCall(strlit key)One(strlit "alloc")[Const(n2w size)]next:prog 64.
Definition YdRy args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:tx_root_allocation=YdRx "txroot" 32(Seq(YdRy[loc "txs";loc "ntx";loc "txroot"])YdRw) /\ YdRw=YdRx "rroot" 32(Seq(YdRy[loc "rcs";loc "ntx";loc "rroot"])Yxr) /\ Yxr=YdRx "bloom" 256(Seq(discard "logs_bloom"[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth(p:prog 64):nat:=match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot")then O else S(tx_allocation_depth q) |Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.
Import finite_map.
Import extra.
Import Qad QaP Qae QT Qax Qey.
Lemma YdRz {F}(s caller:state 64 F)key size tail site args hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->lreach(YdRx key size tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->exists u,lreach(YdRx key size tail)s tail u/\lreach tail u site caller/\ Ya u(strlit key)hp/\memory u=memory s/\Yn u(Yab hp(n2w size)) /\ w2n hp+w2n(n2w size:word 64)<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yy.
Proof.
intros C Hp Cap Path Here.
destruct(Yl9 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs&Ar&L&_);rewrite A in Ar;injection Ar as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(Yoy s _ _ _ _ _ _ _ _ _ C YeA Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yn s ptr)in P;unfold Yn in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdS0 {F}(s caller:state 64 F)call tail site args: ~In args(allcalls(strlit "build_mpt_indexed")call) ->lreach(Seq call tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u/\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&Rest)]].
- contradiction.
- exact(False_rect _(Ex(Yf2 _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma YdS1 {F} p(s:state 64 F)q u r v:lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End Qag3.
Module Qag4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qag3 QaP Qae QN QT QJ SiteTracker Qaq Qad QU Qey QeL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdS2 {F}(s caller:state 64 F)key actual site args next hp frame:let call:=YdRy actual in let tail:=Seq call next in let root:=YdRx key 32 tail in code s=Yi ->lreach root s site caller ->YN site(strlit "build_mpt_indexed")args -> ~In args(allcalls(strlit "build_mpt_indexed")call) ->Yn s hp ->w2n hp<=w2n Yy ->holds frame(memory s) -> (forall u z,lreach root s call u ->Ya u(strlit key)hp ->Yn u(Yab hp(n2w 32)) ->w2n hp+32<=w2n(Yab hp(n2w 32)) ->w2n(Yab hp(n2w 32))<=w2n Yy ->holds frame(memory u) ->evaluate(call,u)=(None,z) ->holds frame(memory z) /\Yn z(Yab hp(n2w 32))) ->exists z,lreach root s next z/\lreach next z site caller/\holds frame(memory z) /\ Yn z(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32)) /\w2n(Yab hp(n2w 32))<=w2n Yy.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(YdRz s caller key 32 tail site args hp C Hp Cap Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
destruct(YdS0 u caller call next site args Apart Rest Here)as(z&Run&Edge&Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept&Hafter).
exists z;split;[exact(YdS1 _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End Qag4.
Module Qag5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qag3 Qag4 QbY Qdc QaP Qae QN QT QJ SiteTracker Qaq Qad QU QeL QSc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdS3 {F}(block s caller:state 64 F)site args hp frame:code block=Yi ->lreach Yi8 block tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3A 2 ->Yn s hp ->w2n hp<=w2n Yy ->holds frame(memory s) -> (forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)]in(Some actual=List.nth_error Y3A 0 \/Some actual=List.nth_error Y3A 1) ->lreach Yi8 block(YdRy actual)u ->Ya u(strlit key)dest ->Yn u mark ->w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n Yy ->holds frame(memory u) ->evaluate(YdRy actual,u)=(None,z) ->holds frame(memory z) /\Yn z mark) ->exists b top,lreach Yi8 block Yxr b/\lreach Yxr b site caller/\ Yn b top/\w2n hp+64<=w2n top/\w2n top<=w2n Yy/\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx&Rc&_).
assert(C0:=Ydb _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(YdS2 s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdRw hp frame C0 Trail Here ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hp Bound Held ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(YdS1 _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))as(r&Step&Rest&Fr&Hr&Grow&Cap).
pose proof(YdS1 _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=Ydb _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(YdS2 r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"]site args Yxr _ frame Cr Rest Here ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hr Cap Fr ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(YdS1 _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))as(b&StepB&RestB&Fb&Hb&GrowB&CapB).
exists b,(Yab(Yab hp(n2w 32))(n2w 32));split;[exact(YdS1 _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End Qag5.
Module Qag6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan Qcr QaP QaS.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaS Qan QQ QbL QaT Qac.
Import SourceSemantics.
Import Qda.
Local Opaque guestAst Yi evaluate.
Import Qzz Qae Qoa Q1e QaOP.
Import QkC Qda ProtectedGlobal Qa2.
Import QaSW QaTX.
Definition YdS4 {F}(s:state 64 F)(hdr:word 64):=exists hp,Yn s hp/\ w2n hdr<=w2n hp/\ w2n hp<=w2n Yy/\ Yb6 s Yc1 Yc0 YG.
Lemma YdS5 {F}(s t:state 64 F)hdr:globals t=globals s ->YdS4 s hdr ->YdS4 t hdr.
Proof. unfold YdS4,Yn,Yb6;intros ->;auto. Qed.
Lemma YdS6 {F}(s t:state 64 F)hdr ret:mapped s ->YdS4 s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YdS4 t hdr.
Proof.
intros M(hp&Hp&Low&Fit&St&Pad&A&P&H&H2)E.
assert(Floor:YaK(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yps _(YsV _)_(YceR _)_ YceQ s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(YbN _ _(YbK(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbN _ _(YbK(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
Theorem YdS7 {F} root(start s t:state 64 F)hp hdr node ret:mapped start ->Ycff root start ->reached root start(Yh guestFn_node_rlp)s ->Yn s hp ->w2n hdr<=w2n hp ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YdS4 t hdr.
Proof.
intros M(Runtime&_)At Hp Low Nd E.
destruct(YcVy root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
destruct(Runtime s hp At Hp)as(Cap&Layout).
assert(Initial:YdS4 s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_&G&_)|(en&z&rv&Ent&_&Same&_&Run&_&G&_)].
- exact(YdS5 s t hdr G Initial).
- apply(YdS5 z t hdr G).
eapply YdS6;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(YdS5 s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End Qag6.
Module Qag7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP QeZ Qaa QHO.
Import Parameters.
Import Qnj QgE Qgb.
Import QaX QAn QQ QbL QfL QaT.
Import SourceSemantics.
Import QeZ QHO QfL QaD.
Local Opaque guestAst Yi evaluate.
Import QaOB QQc QBA Qdm Qom QaA QaOR Qak.
Import QJP QaTX QaOL QaSn QaYv QaTY Qag6 QaYz QaYy.
Theorem YdS8 {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start YcVs s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(YcVs,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YcwX root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_&_&_&Hp0&_&_&Floor&_).
destruct(YdS7 root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia)N Run)as(ptr&len& -> &next&Hp&Base&Cap&Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yo;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(Ycwd after last hdr node next ptr len ret(YJ _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
Theorem YdS9 {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start(Yh guestFn_node_hash)s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->YcwV s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yxc s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVs en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(YcwV en last hdr);apply(YdS8 root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Theorem YdSA {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->Ycff root start ->reached root start nonempty_root_hash s ->Ydq s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycwg s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:YcwV en z hdr).
{ exact(YdS9 root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaE copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Yml u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
pose proof(QeZ.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YdSB {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->Ycff origin start ->reached origin start(Yh guestFn_mpt_root)s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycwg s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit E.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFu s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ym8 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YdSA origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem YdSC {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->Ycff origin start ->reached origin start index_root_tail s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycwg s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(YaE(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YbM _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkA _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YdSB origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(YaE(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVq(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Yml released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End Qag7.
Module Qag8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj QaP Qd1.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL QY Qd1 Qw7 QaKr QaKn.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdO.
Import QaM Qfm Qzz QcW QaTY QaKn QQ QafF QaP.
Theorem YdSD {F}(start head t:state 64 F)mark arr n frame:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start Ytl head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yol head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->holds frame(memory head) -> (forall s u i,reached QG.entry_call start Yhm s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<n ->Yol s arr mark n ->holds frame(memory s) ->evaluate(Yhm,s)=(None,u) ->holds frame(memory u)) ->evaluate(Ytl,head)=(None,t) ->typed_root_handle t mark/\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached Ytl head Ytl s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yol s arr mark n ->holds frame(memory s) ->evaluate(Ytl,s)=(None,t) ->typed_root_handle t mark/\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhm,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfF Yhm eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcI0 start(dec_clock s)Yhm M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
pose proof(RowFrame(dec_clock s)u(w2n ix)Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybf(strlit "m")Yhm eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhm eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhm eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Held Loop).
Qed.
End Qag8.
Module Qag9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qt2 Qw7 QaKr QaOb Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOZ QaKt QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTl QaTn QaTY Qfm QaOk QaTZ QaTk QaUe QaYt Qafa Qafb.
Theorem YdSE input ctxt s0 k row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhm row ->typed_root_handle row h ->Ya row(strlit "m")h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yol row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YLe row slot first second ->evaluate(Yhm,row)=(None,t) ->YLe t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb26 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkA;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YLe st slot first second)by(apply(YcwS row st key(n2w i)slot first second(YJ _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
pose proof(separated_descriptor_setter(pair_check:=YcwQ first second)start M Base(execution_internal_index_insertion start))as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h slot 1 ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good(proj1(YcwR st slot h first second)Wst)ltac:(lia)Ord Call)as(_&After).
exact(proj2(YcwR mid slot h first second)After).
Qed.
End Qag9.
Module QagA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qag8 Qag9 Qafb QaP QaKn Qd1 QT QU QaKr Qw7 Qfm QaTY QG QQ QN QJ Qah Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdSF input ctxt s0 k head t mark arr n frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ytl head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yol head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) -> (forall a,cells frame a ->w2n a+16<=w2n mark/\ (forall key,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->holds frame(memory head) ->evaluate(Ytl,head)=(None,t) ->typed_root_handle t mark/\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
apply(YdSD start head t mark arr n frame M Base(initialized_execution_index_rows input ctxt s0 k D)Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(YcI0 start row Yhm M Base eq_refl Row)as(key&K&Kr&_).
apply(holds_local frame(memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit&Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(YdSE input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr(Order ltac:(lia)key K) (Low key K)Fit(conj P S)Run)).
Qed.
End QagA.
Module QagB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdO Qnj.
Import Parameters.
Import Qnj Qan QaP QuI.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QY QuI QaKp QaKr Qan QQ QbL Qaw QfL QaT Qah Qac.
Import SourceSemantics.
Import QfL.
Local Opaque guestAst Yi evaluate.
Import QBA Qzz Qoa Q1e QaOR QaKr QJP Qak QUt QaKp QuI Qeb.
Import QaTZ QaTY Qai Qgv QaYz QaTa QhW QaTj Qag7 QagA QSs QaP.
Theorem YdSG input ctxt s0 k s t mark dst lower ret arr n frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y5M s mark arr n ->(0<n ->Y0N start arr) ->w2n mark<=w2n Yy ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 -> (forall a,cells frame a ->w2n YG<=w2n a/\ w2n a+16<=w2n mark/\ Y0N start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->holds frame(memory s) ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YrJ _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YrJ _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcI6 start u M B(reached_trans _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Ytl index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Ytl,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfF Ytl eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s Ytl head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_&Arr0&N0&Bound&Size&V0).
destruct(Ycg4 s head mark arr n(conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0)))))Keys Old)as(Ah&Nh&Vh).
assert(Hm:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark)by(apply join_indexed_root_fields;[exact(YcKA u mark Owned)|exact(empty_index_root_fields head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame(memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_&Small&_);lia. }
destruct(YdSF input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order ltac:(intros a Cell;destruct(Cells a Cell)as(_&Small&KeyBefore&_);exact(conj Small KeyBefore))HeldHead Loop)as(Tree&HeldPost).
assert(Handle:Ya post(strlit "m")mark)by(unfold Ya;rewrite(Ybf(strlit "m")Ytl eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:Ycwg post final mark dst).
{ apply(YdSC index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Ycfn start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _)Tree Handle);try assumption.
- unfold Ya;rewrite(Ybf(strlit "out")Ytl eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybf(strlit "mark")Ytl eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame(memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base&Small&_&Apart);apply EndFrame;try assumption;lia.
Qed.
End QagB.
Module QagC.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import QN.
Lemma YdSH {F}(s:state 64 F)f(vs:list(panSem.v 64))ps fn sh b ls rt:code s=Yi ->FLOOKUP Yi f=Some(ps,(fn,sh)) ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->b=fn/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate L].
Qed.
End QagC.
Module QagD.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagB QSs Qaf QN QT QJ QU QeL QaA Qdm QaRx Qae QaP QG QQ Qb7 QcE Qaw QaY Qan Qah QSc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagC.
Local Lemma YdSI {A B}(f:A->option B)x y z c vs:f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.
Theorem YdSJ input ctxt s0 k s t x y out dst hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->let args:=[x;y;Var Local out]in reached QG.entry_call start(discard "build_mpt_indexed" args)s -> (forall ls,QJ.entry_call s(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->YdQ9 start(set_locals ls(dec_clock s))) ->Ya s out dst ->Yn s hp ->w2n dst+32<=dimword 64 -> (forall a,cells frame a ->w2n YG<=w2n a/\w2n a+16<=w2n hp/\ Y0N start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(Yf6 _ M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as(Prior&Saved).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
destruct(YdSI(eval s)x y(Var Local out)_ _ Out A)as(v&w& ->).
assert(E:QJ.entry_call s(strlit "build_mpt_indexed")args body ls rt)by(exists[v;w;ValWord dst];exact(conj A(conj Look(YkA _ _ _ _ Run)))).
destruct(YdSH s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Inputs _ E)as(mark&arr&n&Call&Order&Cap).
pose proof(proj1 Call)as H;change(Yn s mark)in H;unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(At:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(Ycca entry z hp val C Hp Body)].
exact(YdSG input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body(N.le_0_l _)).
Qed.
End QagD.
Module QagE.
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
Import QN QT QU QaD QQ Qbb QfL Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeZ QaY QaCw Qec Qlp QaA Qh4 QfL.
Definition finish_list_tail:=match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import QaS3 Q7T Qa7w Qa1.
Theorem YdSK {F}(s t:state 64 F)dst h n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w h) ->Ya s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(h+n)) /\globals t=globals s/\YdV s t(w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaE header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yo;lia).
destruct(Qh4.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P ltac:(lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YB0 copy eq_refl s u _(proj1 M)Copy)).
pose proof(YI _ _ _ _ Copy M)as Mu.
destruct(YbM _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YbgO entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yml _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
Theorem YdSL {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->w2n dst+9+n+32<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(YkD(n2w n)+n)) /\globals t=globals s/\YdV s t(w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yccv st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w(YkD(n2w n))))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YdSK entry fin dst _ n ret Me Ds H Pn(YbHa _)Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QagE.
Module QagF.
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
Import QN QT QU QQ Qbb QZr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa7w QagE Q7T.
Definition older_words {F}(s t:state 64 F)floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma YdSM {F}(s u:state 64 F)a b dst endp:mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->evaluate(YPh(strlit "rlp_finish_list")[a;b],s)=(None,u) ->exists size,Ya u(strlit "w")(n2w size) /\1<=size/\w2n dst+size<=w2n endp/\ globals u=globals s/\older_words s u(w2n dst) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdSL entry z dst n val M D E ltac:(lia)Run)as(-> &G&Mem).
pose proof(YbHa(n2w n))as Size.
exists(YkD(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QagF.
Module QagG.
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
Import QN QT QU QQ Qbb QZr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQj Q22.
Import Parameters.
Import QagF.
Lemma YdSN {F} (s u:state 64 F)dest src size p:mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->evaluate(YPh(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes/\w2n p+bytes<=YbHi p/\ globals u=globals s/\older_words s u(w2n p) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHl entry z p n val M Base Nn Fit Run)as(k&Lo&Bound& -> &G&Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QagG.
Module QagH.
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
Import QN QT QU QQ Qbb QZr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQj.
Import Parameters.
Import QaCu.
Lemma YdSO {F} (s u:state 64 F)dest src width p:mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->evaluate(YPh(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->Ya u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31/\ globals u=globals s/\YdV s u(w2n p)(1+width) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(YbgH entry z p _ val M Base Nn ltac:(rewrite Id;exact Width)Fit Run)as(R&Bound&G&Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) ;congruence.
Qed.
End QagH.
Module QagI.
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
Import QN QT QU QQ Qbb QZr Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QagH QdL QzO.
Definition YdSP:=match first_loop(Yh guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition YdSQ:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition YdSR:=YPh(strlit "rlp_encode_bytes")[loc "t";YdSQ;Const(n2w 32)].
Definition topic_step:=Seq YdSR(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition YdSS:=Cmp asm.Less(loc "j")(loc "nt").
Definition YdST {F}(start s:state 64 F)base limit:=mapped s/\ exists ptr,Ya s(strlit "t")ptr/\ base<=w2n ptr<=limit/\ globals s=globals start/\(forall a,w2n a+8<=base ->memory s a=memory start a) /\ forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YdSU {F}(start s u:state 64 F)base limit:heapEnd+31<=limit ->limit+128<dimword 64 ->YdST start s base limit ->evaluate(topic_step,s)=(None,u) ->YdST start u base limit.
Proof.
intros Max Fit(M&p&P&Bound&G&Mem&Local)Run.
destruct(Ya2 _ _ _ _ Run)as(x&Call&Tail);destruct(Ya2 _ _ _ _ Tail)as(y&Advance&Inc).
destruct(YdSO s x(loc "t")YdSQ 32 p M P ltac:(lia)ltac:(lia)Call)as(W&End&Gx&Writes&Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(YcZ _ _ _ _ Advance)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
destruct(YcZ _ _ _ _ Inc)as(z&_& ->).
split;[exact(YI _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yo by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem YdSV {F}(s t:state 64 F)p limit:mapped s ->Ya s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->evaluate(While YdSS topic_step,s)=(None,t) ->YdST s t(w2n p)limit.
Proof.
intros M P Bound Max Fit;apply(YbnV(fun u=>YdST s u(w2n p)limit)YdSS topic_step).
- reflexivity.
- intros;assumption.
- intros;eapply YdSU;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End QagI.
Module QagJ.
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
Import QN QT QU QQ Qbb QZr Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q22.
Import Parameters.
Import QaZ Q22 QagF QagG QdL.
Definition YdSW k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma YdSX {F} k src(s t:state 64 F)p n:Ya s(strlit src)p ->Ya s(strlit "w")(n2w n) ->evaluate(YdSW k src,s)=(None,t) ->t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(YcZ _ _ _ _ E)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-;reflexivity.
Qed.
Definition Y31 n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition YdSY a b:=YPh(strlit "rlp_finish_list")[loc a;loc b].
Definition YdSZ:=YPh(strlit "rlp_encode_bytes")[loc "r";Y31 24;Y31 32].
Definition YdSa:=Seq(YdSY "tstart" "t")(Seq(YdSW "r" "tstart") (Seq YdSZ(Seq(YdSW "r" "r")(Seq(YdSY "q" "r")(Seq(YdSW "q" "q") (Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint YaPb(p:prog 64):option(prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>YaPb q|Seq(While _ _)q=>Some q|Seq _ q=>YaPb q|_=>None end.
Theorem YdSb {F}(s t:state 64 F)row topics endp:mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->evaluate(YdSa,s)=(None,t) ->exists q,Ya t(strlit "q")q/\w2n row<=w2n q<=heapEnd+49/\globals t=globals s/\older_words s t(w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Run)as(a&Finish&Tail);destruct(Ya2 _ _ _ _ Tail)as(b&Inc&Tail2).
destruct(YdSM s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n&Wa&N&End&Ga&A&La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YdSX "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in*.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yo;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya2 _ _ _ _ Tail2)as(c&Data&Tail3);destruct(Ya2 _ _ _ _ Tail3)as(d&Inc2&Tail4).
assert(Ma:mapped a)by exact(YI _ _ _ _ Finish M).
destruct(YdSN b c(loc "r")(Y31 24)(Y31 32)pa Ma B ltac:(lia)Data)as(k&Wc&K&Bound&Gc&C&Lc).
unfold YbHi in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdSX "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in*.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yo;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya2 _ _ _ _ Tail4)as(e&Compact&Tail5);destruct(Ya2 _ _ _ _ Tail5)as(f&Inc3&Inc4).
destruct(YdSM d e(loc "q")(loc "r")row pc(YI _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YdSX "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(YcZ _ _ _ _ Inc4)as(z&_& ->).
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yo by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End QagJ.
Module QagK.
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
Import QN QT QU QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQj.
Import Parameters.
Import QaZ QQj QagF QdL QaB QagJ QagI QaCu.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Theorem YdSc {F}(s t:state 64 F)q:mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdSP,s)=(None,t) ->exists next,Ya t(strlit "q")next/\w2n q<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t(w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdW _ _ _ _ _ _ Run)as(logval&z&_&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(r&z1&Read&Run2& ->).
set(u:=set_var(strlit "log")logval s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybg _ _ _ _ Qu)in Read;injection Read as<-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in*.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yo;lia).
destruct(Yhp _ _ _ _ _ _ _ Run2)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&Tail& ->).
change(OPT_MMAP(eval b)[loc "r";Y31 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(Y31 0))as[src|]in Args;[|discriminate Args];injection Args as<-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbgH entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val&Fit&G&W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in*.
destruct(Ya2 _ _ _ _ Tail)as(d&Advance&Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YdSX "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in*.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yo;lia).
destruct(YdW _ _ _ _ _ _ Decl)as(v&z2&V&Decl2& ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as<-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in*.
destruct(YdW _ _ _ _ _ _ Decl2)as(v&z3&V&Decl3& ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybg _ _ _ _ Re)in V;injection V as<-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in*.
destruct(YdW _ _ _ _ _ _ Decl3)as(nt&z4&_&Decl4& ->).
destruct(YdW _ _ _ _ _ _ Decl4)as(j&z5&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq(While YdSS topic_step)YdSa,head)=(None,z5))in Both.
destruct(Ya2 _ _ _ _ Both)as(v&Loop&Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yo;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YI _ _ _ _ Call M).
destruct(YdSV head v ptr(heapEnd+40)Mh Hp ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(Mv&endp&End&Interval&Gv&Mem&Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
destruct(YdSb v z5 q ts endp Mv Qv Tv End ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next&Result&Bound&Gz&Old).
exists next;split;[repeat(apply Ycy;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End QagK.
Module QagL.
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
Import QN QT QU Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QagF QdL QaB QzO.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Definition YdSd:=match first_loop(Yh guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition YdSe:=Cmp asm.Less(loc "idx")(Const(n2w 6)).
Lemma YdSf {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(YdSd,s)=(None,t) ->Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom).
Proof.
intros B Fit Run.
destruct(YdW _ _ _ _ _ _ Run)as(bit&z&_&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(index&z1&_&Run2& ->).
destruct(YdW _ _ _ _ _ _ Run2)as(byte&z2&Shift&Run3& ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in*end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as<-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(YdW _ _ _ _ _ _ Run3)as(bv&z3&_&Stage& ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ya2 _ _ _ _ Stage)as(a&Store&Advance);destruct(YcZ _ _ _ _ Advance)as(v&_& ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yo;lia).
destruct(YF5 _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L&_&W).
split;[repeat(apply Ycy;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem YdSg {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(While YdSe YdSd,s)=(None,t) ->older_words s t(w2n bloom).
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom)).
{ refine(YbnV(fun u=>Ya u(strlit "bloom")bloom/\older_words s u(w2n bloom))YdSe YdSd eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U&Old)E;destruct(YdSf u v bloom U Fit E)as(V&W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End QagL.
Module QagM.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeZ QaY QaA.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA Qa1.
Import ast.
Import Qae QagL QaI3 QaS7 Qad QaI1 QCX Qgc Qcr QaP QaY Quu.
Definition YdSh:=discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma YdSi {F}(s t:state 64 F)st pad front dst n:mapped s ->Yb6 s st pad front ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->evaluate(YdSh,s)=(None,t) ->forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M(St&Pad&Al&Ap&Sp&Pf)Nn Out Fit Room Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(YbnG entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(Yja a(memory entry a)))end.
- unfold Yy8,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YdSj {F}(s t:state 64 F)hp bloom st pad front n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(Yc5Y _ _ _ hp ret M Heap Run)as(b&fin&Mb&Lb&Data&Alloc&End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Gb;exact Heap).
destruct(Ycd1 b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&last&Mc&Lc&Mem&Hc&Room&Top&Body&Last&_&Gc).
destruct(YaE YdSh _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:Yb6 c st pad front)by(unfold Yb6 in*;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YdSi c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in*;pose proof(w2n_lt Yy);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybf(strlit "bloom")YdSh eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->).
set(head:=set_var(strlit "idx")idx u)in*;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(YdA(While YdSe YdSd)_ head z ret(fun a b w E=>YfF(While YdSe YdSd)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaE Yc5P _ _ _ _ eq_refl Tail2)as(e&Release&R).
pose proof(YI _ _ _ _ Hash Mc)as Mu;pose proof(YI _ head _ _ Loop Mu)as Mv.
pose proof(Yc5R v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YdSg head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End QagM.
Module QagN.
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
Import QN QT QU QaD QQ Qbb Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QdL QzO.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA Qa1.
Import ast.
Import Qae QagL QaS7 Qad QaI1 Qcr QaP Quu QagM Qom Qag QlY.
Lemma YdSk {F}(s t:state 64 F)hp:Ya s(strlit "mark")hp ->evaluate(While YdSe YdSd,s)=(None,t) ->Ya t(strlit "mark")hp.
Proof.
intros H;apply(YbnV(fun u=>Ya u(strlit "mark")hp)YdSe YdSd eq_refl(fun _ I=>I));[|exact H].
intros u v U E;pose proof(Yp1(strlit "mark")YdSd 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn[Yvy]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem YdSl {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yn t hp.
Proof.
intros M H Fit Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Mark&Alloc& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold Yn in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mk:Ya b(strlit "mark")hp)by(unfold b;at_words).
destruct(Ycd1 b last(strlit "h")(Const(n2w 32))_ 32 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&fin&Mc&Lc&_&_&_&_&Body&_&G&_).
assert(Kc:Ya c(strlit "mark")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(YaE YdSh _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Ku:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Ybf(strlit "mark")YdSh eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->);set(head:=set_var(strlit "idx")idx u)in*.
assert(Kh:Ya head(strlit "mark")hp)by(unfold head;at_words).
destruct(YdA(While YdSe YdSd)_ head z ret(fun a b w E=>YfF(While YdSe YdSd)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaE Yc5P _ _ _ _ eq_refl Tail2)as(e&Rel&R).
pose proof(YI _ _ _ _ Hash Mc)as Mu;pose proof(YI _ head _ _ Loop Mu)as Mv.
destruct(YbVq v e hp(proj1 Mv)(YdSk head v hp Kh Loop)Rel)as(_&_&Store).
pose proof(return_state _ _ _ _ R)as ->;unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdSm {F}(s t:state 64 F)st pad front ret:code s=Yi ->Yb6 s st pad front ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yb6 t st pad front.
Proof.
intros C(St&Pad&Bounds)Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A&B).
pose proof(Yap _ _ A(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as S.
pose proof(Yap _ _ B(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as P.
unfold Yb6;rewrite S,P;auto.
Qed.
End QagN.
Module QagO.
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
Import QN QT QU QaD QQ Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaA.
Import Parameters.
Import QaZ QdL QaB QzO.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaA Qa1.
Import ast.
Import Qae QagL Qad Qcr QaP QaY Quu QagM QagN QpZ.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yy.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv(s:state 64 F):=mapped s/\Ya s(strlit "out")out/\Yn s hp/\ Yb6 s st pad front/\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcU s t k).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[apply Ycy;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(YdW _ _ _ _ _ _ Run)as(v&u&_&Tail& ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya2 _ _ _ _ Run)as(u&A&B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(YbnV bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(YcZ _ _ _ _ Run)as(v&_& ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M&O&H&S&W)Call;pose proof(YI _ _ _ _ Call M)as Mt.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yh guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YdSl entry z hp val M H Hi Run)|split;[exact(YdSm entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(YdSj entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yh guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YdSn {F}(s t:state 64 F)hp out st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "out")out ->w2n out<=heapEnd ->evaluate(Yh guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaE(YGF(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u&Clear&Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQv s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i&z2&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(YdA bloom_rows _ head z2 ret(fun a b w E=>YfF bloom_rows eq_refl a b _ E)Both)as(v&Loop&Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yn head hp)by(change(Yn u hp);unfold Yn;rewrite G;exact H).
assert(Sh:Yb6 head st pad front)by(change(Yb6 u st pad front);unfold Yb6;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End QagO.
Module QagP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp Qan QlY Qcr QlJ QG QkC.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QtW Qan QlY Qcr QkC QaP.
Definition YdSo(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma YdSp:forallb(YaF YdSo YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdSq {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YdSo YKO a=true ->YdSo p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ YdSp _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YdSr {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YdSo p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdSq YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdSq Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdSq YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End QagP.
Module QagQ.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qan QG QkC.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qae Qad.
Import alignment.
Import Qan QkC QagO QaP QaA Qdc QaY QagP Qac QagC.
Theorem YdSs {F}(start s t:state 64 F)expr out hp frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->Ya s(strlit "bloom")out ->Yn s hp ->w2n hp<=w2n Yy ->w2n out<=heapEnd -> (forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp/\w2n a+8<=w2n out) ->holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YdSr start s(discard "logs_bloom"[expr;loc "bloom"])M Base eq_refl At)as Scratch.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(YdSH s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High&Low&Before);exact(YdSn entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End QagQ.
Module QagR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qaq QeL QN SiteTracker QJ QSc.
Open Scope N_scope.
Import extra.
Import Qag3 Qad QT Qax Qey.
Local Definition YdSt:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition YdSu:=match YdSt with Seq _ q=>q|_=>Skip end.
Local Definition YdSv:=List.nth 2 Y3A[].
Local Example actual_withdrawal_output:withdrawal_root_allocation=YdRx "wroot" 32(Seq(YdRy YdSv)YdSu) /\ allcalls(strlit "build_mpt_indexed")YdSu=[].
Proof. split;reflexivity. Qed.
Theorem YdSw {F}(s caller:state 64 F)site args:code s=Yi ->lreach withdrawal_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(Yl9 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(Yoy s _ _ _ _ _ _ _ _ _ C YeA Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(Yf2 _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End QagR.
Module QagS.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QagQ Qag3 QagR QaY Qdc QaP Qae Qaf QN QT QJ SiteTracker Qaq Qad QQ QG Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdSx {F}(start s caller:state 64 F)site args hp frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yxr s ->lreach Yxr s site caller ->YN site(strlit "build_mpt_indexed")args ->Yn s hp ->w2n hp<=w2n Yy -> (forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in Path,At.
destruct(YdRz s caller "bloom" 256 _ site args hp C Hp Bound Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(YdS0 u caller call withdrawal_root_allocation site args ltac:(change(~In args[]);auto)Rest Here)as(z&Bloom&Next&To).
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Step))as A.
assert(B:reached QG.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(YdSs start u z expr hp(Yab hp(n2w 256))frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front&Old);repeat split;try assumption;lia. }
rewrite(YdSw z caller site args(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ A)Next)To Here);exact HeldZ.
Qed.
End QagS.
Module QagT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QaP QaIv QaM Qaj QaX Qa2 Qcr QaXY.
Import extra.
Import Qab Qo3 Qho.
Import ProtectedGlobal Qa2.
Import QaXh.
  Definition YdSy {F}(s:state 64 F)si pl frontier:=exists hp fp sp st pad,YaI s hp fp sp/\YbA hp fp sp/\Yb6 s st pad frontier/\ w2n frontier<=w2n si/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\ w2n frontier<=w2n(pl+n2w 40)%w/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc94(memory s)pl 40.
Lemma YdSz {F}(s:state 64 F)si pl fr:YdSy s si pl fr ->YcqU s si.
Proof. intros(hp&fp&sp&st&pad&H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F)si pl fr:Yx t=Yx s ->YdSy s si pl fr ->YdSy t si pl fr.
Proof.
intros Same(hp&fp&sp&st&pad&H).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory t=memory s)in Mem;change(globals t=globals s)in Gr.
exists hp,fp,sp,st,pad;unfold YaI,Yb6,Yc94 in*;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition YdT0 {F}(s:state 64 F)si:=exists pl fr,YdSy s si pl fr/\Q si pl.
Theorem YdT1 {F}(s t:state 64 F)si pl fr ret:mapped s ->YdSy s si pl fr ->evaluate(Yh guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->YdSy t si pl fr.
Proof.
intros M(hp&fp&sp&st&pad&P&O&Sc&Lo&Sr&Obj&PlLo&Pr&k&Bound&Count)Run.
assert(Init:YcqD s s hp fp sp)by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(YcqL s s t hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&G&Cells).
assert(Keys:forall key,List.In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros key K;exact(YbN key _(@Qa2.YbK F key 14)_(Ycqz key K)s t _(proj1 M)Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold Yb6;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.
End Explicit.
End QagT.
Module QagU.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg Qak Qaj QQ QY QaW Qgy QbH QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa QcH QgD QaW Qg5 Qef Qbp Qac Qak Qaj QeV Qhf QhO Qfm Qan QaJ Qgu QaZ5 QaYp QaO QcZ Qab QaX8 Qdb QaX7 QaV9 QaX9 Qd1 QaYr QaXa Qbg Qgr Qho Qcv QagT.
Example allocation_after_state_init:forallb(cut_entry Yea YcqW YOX)(functions guestAst)=true/\ Yfu Yea YcqW YOX QG.entry_call=true/\ Yfu Yea YcqW YOX Yp7=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(YaF YcqW YXe)(functions guestAst)=true/\ excludes_site YcqW YXe Ygo=true/\YcqW Yp7=true/\ YcqW constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdT2 f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition YdT3:=match Yp7 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(YaF YcqW YdT2)(functions guestAst)=true/\ excludes_site YcqW YdT2 YdT3=true/\YdT2(strlit "alloc")=true/\ Yp7=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]YdT3.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdT4:YcqW Yp7=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
  Lemma YdT5 {F}(s u:state 64 F):code s=Yi ->reached Yp7 s Yp7 u ->u=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_& ->)|(a&t&Edge&Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table&Cont&Alloc&Shape).
pose proof YdT4 as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(YaU _ _ Table _ _ _ _(YfB _ _ _ _ C Edge)No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(YaU _ _ Table _ _ _ _(YfB _ _ _ _ C Edge)Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma YdT6 {F} p q(s u:state 64 F):YcqW(Seq p q)=false ->excludes_site YcqW(fun _=>false)p=true ->code s=Yi ->reached(Seq p q)s Yp7 u ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t Yp7 u.
Proof.
intros Off Ex C Visit;destruct(Ya5 _ _ _ _ Visit)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdT4 as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(YaU YcqW(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub)as No;pose proof YdT4;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma YdT7 {F} k e p(s u:state 64 F):YcqW(Dec k One e p)=false ->reached(Dec k One e p)s Yp7 u ->exists v,eval s e=Some v/\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)Yp7 u.
Proof.
intros Off Path;destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdT4 as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem YdT8 {F}(s sys:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->reached YeH s Yp7 sys ->exists h,reached YeH s Yyo h/\reached Yyo h Yp7 sys/\YcoS h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YcoX in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(YdT6 a b st sys eq_refl eq_refl C Path)as(s1&Skip&R1&P1)end;rewrite evaluate_eqn in Skip;injection Skip as<-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdT7 k e b st sys eq_refl P1)as(v&Read&R2&P2)end.
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdT7 k e b st sys eq_refl P2)as(v&ReadN&R3&P3)end.
destruct(Yg4 _ _ _ ReadN)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdT7 k e b st sys eq_refl P3)as(v& [= <-] &R4&P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in*end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(YdT6 a b st sys eq_refl eq_refl C P4)as(mid&Scan&R5&Suffix)end.
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(YcoV entry mid arr n Cap T Nn I Scan)as(Pos&Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(YdT6 a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h&Final&R6&End)end;rewrite evaluate_eqn in Final;injection Final as<-.
exists mid;split;[rewrite checked_header_scan_shape;unfold YcoX;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(Ygp _(@YhH F)Y54 eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybf(strlit "si")Y54 eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YdT9 input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yp7 sys ->exists h hdr si pl key bs arr n,Yif start si/\reached QG.entry_call start Yyo h/\ reached Yyo h Yp7 sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcB h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YcwH(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yol h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTf input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(YcoO input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(YcwO input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(YdT8 st sys pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqi st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(YcoW st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
  Theorem YdTA input ctxt s0 k s si lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yp7 s ->Ya s(strlit "si")si ->lower<=clock s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists pl(hdr:word 64),YdSy s si pl YG/\Yif start si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdT9 input ctxt s0 k s D At)as(h&hdr&si0&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof YdT4 as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h Yp7 s)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)].
{ exfalso;pose proof(f_equal YcqW Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 allocation_excluded)Ygo(set_locals ls(dec_clock h))Yp7 s(proj1 Mh) (proj1(proj2 allocation_excluded))Tail)as No;congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Ygo,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(AtE:reached QG.entry_call start Ygo entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si0)by reflexivity.
pose proof(Yay _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:Yya start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(Ycwq input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
  change(reached(Seq panLang.Skip Yp7)out Yp7 s)in Tail.
destruct(YdT6 panLang.Skip Yp7 out s eq_refl eq_refl(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Tail)as(t&Skip&_&Self).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(YdT5 out s(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Self)as ->.
assert(SiEq:si=si0)by(unfold Ya in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold Ya in Si;rewrite Si in SiS;injection SiS as<-;reflexivity).
subst si.
destruct(YcqZ start out lower M(Yac _ _ _ D)Prior Saved At Cut)as(hp&fp&sp&P&O).
assert(Floor:YaK(w2n hdr)(globals out))by(exact(Ycou entry fin(w2n hdr)ret(proj1 Mh)ltac:(exists hdr;split;[exact H|lia])Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z&Z&Lo&_);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as<-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite Yo;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,Yc1,Yc0;split;[exact P|split;[exact O|split;[exact(YcqY start out M(Yac _ _ _ D)At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End QagU.
Module QagV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QaP QaD QaM QfB QaX Qa2 Qcr Qac.
Import extra.
Import QaXd Qae QeX Qaf Qab Qo3 QaXe QaXf QaXg.
Import ProtectedGlobal Qa2.
Import QaXi QagT Qeq QaY2.
  Theorem YdTB {F} root(start s t:state 64 F)si pl fr ret(I:state 64 F ->Prop):mapped start ->reached root start YxR s ->I(Yj s) -> (forall u,I(Yj u) ->YdSy u si pl fr) ->Yyg root start I Ycqv ->evaluate(YxR,s)=(Some(panSem.Return ret),t) ->YdSy t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route&Check).
destruct(Yhd _ _ _ _ Route _ _ _ _ _ Site Run)as(u&last&Path&Reach&_&End).
pose proof(Ycqy root start I(proj1 M)Writers _ _ _ _ Path Site Check Count)as Inv.
destruct(Layout u Inv)as(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell).
destruct(Ycqu u last hp fp sp st pad fr ret(path_mapped _ _ _ _ M Reach)P O Sc End)as(Ptr&Scratch&W).
destruct(Ysl _ _ _ _ _ Path _ _ End)as(z&Body&Mg);rewrite Run in Body;injection Body as<-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem YdTC {F}(start en t:state 64 F)ws si pl fr ret:mapped start ->reached QG.entry_call start YxR en ->FLOOKUP(globals en)Yib=Some(ValWord ws) ->YdSy en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->evaluate(YxR,en)=(Some(panSem.Return ret),t) ->YdSy t si pl fr.
Proof.
intros M Root Ws(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell)Above AbovePl Run.
pose proof(YctE start en ws M Root Ws)as Words.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>YaI u hp fp sp/\Yb6 u st pad fr/\memory u si=panSem.Word pl/\ memory u(pl+n2w 40)%w=panSem.Word(n2w k)).
apply(YdTB YxR en en t si pl fr ret I Men(reached_root _ _)ltac:(unfold I;auto 6));[| |exact Run].
- intros u(Ptr&Scratch&A&B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E(Ptr&Scratch&A&B).
assert(Keys:forall key,List.In key Ycqr ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)by(intros key K;exact(Qa2.YbK key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YJ _ _(proj1 Men)_ _ Reach)E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above)as W.
pose proof(Words f vs pc ls sh H L u v val Reach E(pl+n2w 40)%w AbovePl)as V.
unfold I,YaI,Yb6;change(globals(Yj v))with(globals v);change(memory(Yj v))with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import QJ Qd1.
Definition YdTD {F}(start:state 64 F)(si pl:word 64):=forall ws,Yn(YcJ start)ws ->w2n ws+640<=w2n si/\w2n ws+640<=w2n(pl+n2w 40)%w.
    End QagV.
Module QagW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QZ QN QT QU QQ Qac QG QJ Qak QaA Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QnM QaX QaJ QaR.
Open Scope N_scope.
Import QbH QPK QaP Qaa Qad Qcb Qef Qdb QaD Qia QaXL QaXM Qcx QeE Qh9 QaIv QaZ QaM Qaj QcZ QaX QU Qdc Qa2 QaY Q8E QaXZ Qcr QaXY QhT Qac.
Import extra.
Import Qak QaJ Qab Qo3 Qho.
Import ProtectedGlobal Qa2.
Import QY Qav Qc9 QagT QagV QagU QaZ9 Qeq QlG Qah Qaw Qan QJ Qag Qai QcC.
Lemma YdTE {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b&u&_&Edge&Tail);pose proof(YBD _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
  Definition YdTF {F}(start:state 64 F)lower:=forall s si,reached QG.entry_call start YoD s ->lower<=clock s ->Ya s(strlit "si")si ->exists hp fp sp pl,YaI s hp fp sp/\YbA hp fp sp/\w2n si+8<=w2n hp/\ memory s si=panSem.Word pl/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc94(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem YdTG {F}(start:state 64 F):mapped start -> (forall s si,reached QG.entry_call start Yp7 s ->lower<=clock s ->Ya s(strlit "si")si ->YdT0 Q s si) ->forall t si,reached QG.entry_call start Ysa t ->lower<=clock t ->Ya t(strlit "si")si ->YdT0 Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U&Slot&Check&Pure).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Site)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Ym5 _ _ _ _ _ _ _ U Slot(proj1 Ms)Path)as Vars;pose proof(YdTE _ _ _ _ _ Path)as Later.
destruct(Counts s si At ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Si))as(pl&front& (hp&fp&sp&st&pad&P&O&Scratch&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell) &Qp).
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl0[seq_second;binding_tail;seq_second;seq_second]YcqT _ _ _ _ _ Ysa s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAC _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb6 b st pad front).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa2.YbK(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.YbK(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(YcqQ b u(loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YcqT YcqS Ysa)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(Ygp _ YcqK _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold YaI,Yb6;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem YdTH {F}(start:state 64 F):mapped start -> (forall s si,reached QG.entry_call start Yp7 s ->lower<=clock s ->Ya s(strlit "si")si ->YdT0 Q s si) -> (forall si pl fr s en out ret,reached QG.entry_call start Yny s ->Ya s(strlit "si")si ->reached YIV s YxR en ->YdSy en si pl fr ->Q si pl ->evaluate(YxR,en)=(Some(panSem.Return ret),out) ->YdSy out si pl fr) ->YdTF start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry&U&Slot&Spine&Pure).
destruct(YeW _ _ _ _ start t Entry(proj1 M)At)as(s&Vs&q&z& [= <-] &Edge&_& ->).
assert(Check:evaluate(YIV,s)=(None,t))by(inversion Edge;subst;assumption);pose proof(YBD _ _ _ _ Edge)as Late1.
assert(Sis:Ya s(strlit "si")si)by(unfold Ya in*;rewrite(proj1(YyI _ _ _ _ Check))in Si;exact Si).
destruct(YeW _ _ _ _ start s U(proj1 M)Vs)as(b&V&Steps).
pose proof(path_mapped _ _ _ _ M V)as Mb.
pose proof(Ym5 _ _ _ _ _ _ _ U Slot(proj1 Mb)Steps)as Vars;pose proof(YdTE _ _ _ _ _ Steps)as Late2.
destruct(YdTG start M Counts b si V ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Sis))as(pl&fr&Pre&Qp).
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl0[seq_second;seq_second;seq_second] (YkZ "validate_header")_ _ _ _ _ Yny b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdT1 Q en mid si pl fr rv Mb Pre Run)as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkZ "validate_header")YcqP Yny)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygp no_reads YhH _ Pure c last _(proj1 Mc)Prefix)).
assert(PreS:YdSy s si pl fr)by(exact(counted_same mid s si pl fr Same Post)).
destruct(YbM _ _ _ _ _ Check Logic.I)as(args&pc2&ps&sh&ret&out&Args2&L&Eval&_& ->).
assert(Clock:clock s<>0)by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn YIV)in Bad;cbn[evaluate_body YIV]in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxR,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs)as Ms.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn2 L)as ->.
assert(HeaderEntry:reached YIV s YxR(set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with(rt:=sh);exists args;repeat split;eassumption]. }
apply YcqV;apply(YdSz _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.
Theorem YdTI {F}(start pub:state 64 F)n:mapped start ->reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")n ->exists en si pl,reached QG.entry_call start Yi8 en/\clock pub<=clock en/\Ya en(strlit "si")si/\ memory en si=panSem.Word pl/\Yl en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(YeW _ _ _ _ _ _ block_array_path(proj1 M)Site)as(st&At&Tail).
pose proof(YdTE _ _ _ _ _ Tail)as T0;destruct Tail as(q&after& [= <-] &Edge&Steps).
assert(Alloc:evaluate(YtK,st)=(None,after))by(inversion Edge;subst;assumption).
pose proof(Ym5[seq_second;binding_tail;seq_second]YcpN(Seq Yqw YsO)Yul(strlit "ntx")after pub(proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At)))Steps)as Slots.
rewrite(YavF _ _ _ _ _ Alloc)in Slots.
destruct(YeW _ _ _ _ _ _(proj1 count_read_path) (proj1 M)At)as(en&Re&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
pose proof(YBD _ _ _ _ E1)as T1;pose proof(YBD _ _ _ _ E2)as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(pl& ->);destruct(YMK en(strlit "si")0 pl V)as(si&Si&Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(count& ->);destruct(YMK _(strlit "pl")40 count V)as(pl2&Pl&C)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as<-.
unfold Ya in N;rewrite Slots in N;cbn[locals set_var set_locals]in N;rewrite FLOOKUP_UPDATE in N;injection N as<-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold Yl in Object;rewrite(proj1 WORD_ADD_0)in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yi8 en ->exists u,reached QG.entry_call start Yo6 u/\clock en<=clock u/\ globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygi YcpX Ymt YcpY Decl Parents QG.entry_call start en Yi8(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
pose proof(YBD _ _ _ _ Edge)as T;apply bool_decide_spec in Name;subst f.
pose proof(YaU YcpZ(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycpa p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem YdTJ {F}(start pub:state 64 F)n:mapped start ->reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")n ->exists s si,reached QG.entry_call start YoD s/\clock pub<=clock s/\Ya s(strlit "si")si/\ forall hp fp sp previous,YaI s hp fp sp ->YbA hp fp sp ->w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->Yl s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(YdTI start pub n M Site N)as(en&si&pl&At&T0&Si&Obj&Count).
destruct(timed_execute_caller start en M At)as(c&Call&T1&_&Mc&_&SiC).
destruct execute_from_setup as(Q&U&Ch&Slot).
destruct(YeW _ _ _ _ start c Q(proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(YeW _ _ _ _ start c U(proj1 M)Z)as(s&Src&Steps).
pose proof(YdTE _ _ _ _ _ Steps)as T2;pose proof(path_mapped _ _ _ _ M Src)as Ms.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 Ms)Steps))as(last&Run&Mg).
change(follows_route(seq_second::seq_second::Y49)YoD s Yzy c)in Steps.
destruct Steps as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavI,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y49(YkZ "execute_block")YavH Yzy)by(exact(proj2(proj2 U))).
pose proof(Ym5 _ _ _ _ _ _ _ U' Slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest)as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold Ya in*;rewrite SiC,Slots,(YavF _ _ _ _ _ Alloc)in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(YcpW s last hp fp sp Ms P O Run)as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as<-;unfold Yl in*;rewrite<-(Rel _ Lp);exact Count.
Qed.
Lemma YdTK {F}(start:state 64 F)lower:mapped start ->YdTF start lower ->forall u n,reached QG.entry_call start Yul u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(YdTJ start u n M Site N)as(s&si&At&Late&Si&Transfer).
destruct(Count s si At ltac:(lia)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&k&Cap&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yl in Stored;rewrite Word in Stored;injection Stored as<-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia).
change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia.
Qed.
Example validation_call_keeps_workspace':keeps_key Yib YL0 YIV=true/\YkZ "validate_header" Yny=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YdTL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YdTF start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YdTH(YdTD start)lower start M).
- intros s si At Cut Si.
destruct(YdTA input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl&hdr&Layout&Digit&Gap&PlHi).
exists pl,YG;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite Yo by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps&Mark).
destruct(Ycwz start s Yny M(Yac _ _ _ D) (YHh _ _ D)Mark Vs)as(ws&Hw&Ws).
assert(Root:reached QG.entry_call start YxR en)by(eapply reached_trans;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)Yib=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ workspace_table_checked YIV s YxR en(proj1(path_mapped _ _ _ _ M Vs))Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove&PlAbove).
exact(YdTC start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
  Theorem YdTM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall u n,reached QG.entry_call start Yul u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YdTK start lower M(YdTL input ctxt s0 k lower D Prior Saved)).
Qed.
End QagW.
Module QagX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaO.
Open Scope N_scope.
Import Classical.
Import string.
Import QaM QaO.
Definition bound_shape {F}(s:state 64 F)key sh:=exists v,FLOOKUP(locals s)key=Some v/\ shape_of v=sh.
Definition YdTN key(accept:shape->bool)name actual known:=if bool_decide(key=name:>mlstring)then accept actual else known.
Fixpoint shape_spine(mark:prog 64->bool)key(accept:shape->bool)known p:bool:=if mark p then known else match p with|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept(YdTN key accept k actual known)b|Seq a b=>shape_spine mark key accept(known&&framed key a)b|_=>false end.
Lemma YdTO {F} key sh accept k actual known(s t:state 64 F)v: (forall sh',accept sh'=true ->sh'=sh) ->shape_of v=actual -> (known=true ->bound_shape s key sh) ->YdTN key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold YdTN;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w&W&S);exists w;split;[|exact S].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem YdTP {F} mark target(u:state 64 F)p s key sh accept: (forall sh',accept sh'=true ->sh'=sh) ->caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true -> (known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn[shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply YdTO;auto.
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K&Frame);destruct(Live K)as(v&V&S).
exists v;split;[rewrite(Ybf _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply YdTO;auto.
Qed.
End QagX.
Module QTb.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qav Qhf QaM Qdu QkD Qhl QWz QUo QgF Qbg QaW.
Definition YdTQ(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=Yn6 f&&negb(bool_decide(f=strlit "process_transaction")).
Definition YdTR:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition YdTS(p:prog 64):=match p with|Dec k sh e(Seq a(Seq b c))=>Some(k,sh,e,a,b,excludes_site YdTQ outside_transaction c) |_=>None end.
Definition YdTT:=Some(strlit "stable_lp",One,YdJm,YdTR,YdJs,true).
Example stable_element_paths:forallb(cut_entry YdJj YdTQ(fun _=>true))(functions guestAst)=true/\ Yfu YdJj YdTQ(fun _=>true)Yb4=true/\ Yfu YdJj YdTQ(fun _=>true)YdJp=false/\ map YdTS(YeM YdJj Yb4)=[YdTT;YdTT] /\ forallb(YaF YdTQ outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdTU p:YdTS p=YdTT ->exists rest,p=Dec(strlit "stable_lp")One YdJm(Seq YdTR(Seq YdJs rest)) /\ excludes_site YdTQ outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold YdTT;intros E;injection E as -> -> -> -> ->Ex;eauto.
Qed.
Local Opaque Yb4 guestAst Yi.
End QTb.
Module QagY.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QbF Qhl Qgv QaeY Qoz.
Import alignment.
Import Qav QA4 Qhf QaM Qdu QkD Qhl QTl QagX QbL.
Inductive receipt_payload:=receipt_first|receipt_second|receipt_log_pointer.
Definition YdTV k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition YdTW k:=match k with receipt_log_pointer=>One|_=>Comb[One;One]end.
Definition YdTX k(p:prog 64):=match k,p with|receipt_first,Store _(RField 0(Var Local n))=>bool_decide(n=strlit "rc") |receipt_second,Store _(RField 1(Var Local n))=>bool_decide(n=strlit "rc") |receipt_log_pointer,Store(Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs") |_,_=>false end.
Definition YdTY k(p:prog 64):=match p with Seq a b=>YdTX k a&&negb(YdTX k b)|_=>false end.
Definition YdTZ k s:=match k,s with|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma YdTa k sh:YdTZ k sh=true ->sh=YdTW k.
Proof. destruct k,sh;cbn[YdTZ YdTW];try discriminate;try reflexivity;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,YdJf(YdTX k)(YdTY k) /\ forallb(YaF(YdTY k)YyP)(functions guestAst)=true/\ checked_spine(YdTY k)YyP Yb4=true/\ shape_spine(YdTY k)(YdTV k)(YdTZ k)false Yb4=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YdTb {F}(s u:state 64 F)k a e v:code s=Yi ->reached Yb4 s(Store a e)u ->YdTX k(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin&Closed&Check&Shape).
destruct(YdJg _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YWj _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdTP _ _ _ _ _ _ _ _(YdTa k)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdTY]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn[YdTX]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
all:cbn[YdTV]in Var;cbn[YdTW]in Sh.
1,2:destruct(YIh raw Sh)as(w&z& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
destruct(YfD raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End QagY.
Module QDW.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM QDK Qdu QkD Qhl QTl QbL QUo QTb QagY QOs Qdb Qam.
Definition YR6 high:exp 64:=Op asm.Add([Ybb(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++ (if high:bool then[Const(n2w 8)]else[])).
Definition YdTc:list(exp 64*exp 64):= [(YR6 false,RField 0(Var Local(strlit "rc"))); (YR6 true,RField 1(Var Local(strlit "rc"))); (Var Local(strlit "slot"),panLang.Load One(YdJo(strlit "lp"))); (Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition YdTd p:=YdJT p&&negb(YdK0 p||YdJc p||YdTQ p).
Example remaining_stores_checked:filter YdTd(invariant_sites YL5 Yb4) =map(fun ae=>Store(fst ae)(snd ae))YdTc/\ filter YdTQ(invariant_sites YL5 Yb4)=[YdJp].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdTe {F}(s u:state 64 F)a e v:code s=Yi ->reached Yb4 s(Store a e)u ->List.In(a,e)YdTc ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At[E|[E|[E|[E|[]]]]]V;injection E as<- <-.
- exact(YdTb s u receipt_first _ _ v C At eq_refl V).
- exact(YdTb s u receipt_second _ _ v C At eq_refl V).
- exact(Yg4 u _ v V).
- exact(YdTb s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End QDW.
Module QagZ.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT Q1t Qo3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAE QaAF QaU Qax.
Lemma YdTf {F}:@YDq(strlit "EvmErr")F(Yh guestFn_alloc).
Proof.
apply(Yzr _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite YO8 in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbV7|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma YdTg {F}:@YDq(strlit "EvmErr")F(Yh guestFn_lst_push).
Proof.
apply(Yzr _(fun f=>(bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+rewrite YeA in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YdTf|discriminate L].
+rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t err _;exact(YbO6 s t _ err).
- vm_compute;reflexivity.
Qed.
Lemma YdTh {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_lst_push,s)=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn[Yah]in Flow;subst tag;exfalso;exact(YdTg s t err C E).
Qed.
End QagZ.
Module QSH.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM QbF QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM QbD QDK Qdu Qaq Qak QkD Qhl QcC QTl QbL QUo QagY Qdb Qam QaW QagZ QvY.
Definition YJl(stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition YS3(stable:bool):N:=if stable then 72 else 40.
Definition Y2r stable:list(exp 64):=[Ybb(strlit "bo")(YS3 stable);Const(n2w 8)].
Definition Y8L stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs")else panLang.Load One(YdJo(strlit "lp")).
Definition YdTi stable:=Store(Var Local(YJl stable))(Y8L stable).
Definition YdTj stable(p:prog 64):=if stable:bool then YdTX receipt_log_pointer p else match p with Store(Var Local k)(panLang.Load One(Op asm.Add[Var Local name;_]))=>bool_decide(k=strlit "slot") &&bool_decide(name=strlit "lp")|_=>false end.
Definition YdTk stable(p:prog 64):=match p with Seq a b=>YdTj stable a&&negb(YdTj stable b)|_=>false end.
Definition YdTl(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition YdTm(p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition YdTn stable:=Some(YJl stable,One,strlit "lst_push",Y2r stable).
Definition YdTo(p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings:map YdTm(filter YdTo(invariant_sites YL5 Yb4))= [YdTn false;YdTn true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,YdJf(YdTj stable)(YdTk stable) /\ YdJf(YdTk stable)YdTl/\ map YdTm(YeM(Yjw(YdTk stable))Yb4)= [YdTn stable;YdTn stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YdTp {F}(s:state 64 F)frame:=forall stable tail u l,reached Yb4 s(DecCall(YJl stable)One(strlit "lst_push")(Y2r stable)tail)u ->eval u(Ybb(strlit "bo")(YS3 stable))=Some(ValWord l) ->YcNG u l(cells frame).
Lemma YdTq {F}stable(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "lst_push")(Y2r stable)b ls rt ->exists l,eval u(Ybb(strlit "bo")(YS3 stable))=Some(ValWord l) /\ b=Yh guestFn_lst_push/\ set_locals ls(dec_clock u)=YML u l.
Proof.
intros C(vs&A&L&_);cbn[Y2r extra.OPT_MMAP]in A.
destruct(eval u(Ybb(strlit "bo")(YS3 stable)))as[val|]eqn:E;[|discriminate A].
destruct(Yg4 u _ _ E)as[l ->];injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exists l;repeat split.
Qed.
Lemma YdTr stable p:YdTm p=YdTn stable ->exists tail,p=DecCall(YJl stable)One(strlit "lst_push")(Y2r stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.
Theorem YdTs {F}(s:state 64 F)frame p args:code s=Yi ->YdTp s frame ->List.In p(invariant_sites YL5 Yb4) ->YN p(strlit "lst_push")args ->YcR Yb4 s(fun st=>holds frame(memory st))p(strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:YdTo p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Member:List.In p(filter YdTo(invariant_sites YL5 Yb4)))by(apply filter_In;auto).
pose proof(in_map YdTm _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(YJl stable)One(strlit "lst_push")(Y2r stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdTr;symmetry;exact E. }
destruct Site as(stable&tail& ->);destruct Here as(_& <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(YJ _ _ C _ _ At)as Cu.
destruct(YdTq stable u b ls rt Cu Enter)as(l&Operand& -> &State).
destruct(YdTh(set_locals ls(dec_clock u))z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YdTt {F}stable(s u:state 64 F)frame dst:code s=Yi ->YdTp s frame ->reached Yb4 s(YdTi stable)u ->eval u(Var Local(YJl stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First&Second&Shapes).
assert(Mark:YdTj stable(YdTi stable)=true)by(destruct stable;reflexivity).
destruct(YdJg _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdTk]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdTk stable(Seq(YdTi stable)q2)=true)by(cbn[YdTk];rewrite Mark,R;reflexivity).
destruct(YdJg _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdTl]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YJ _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>pose proof(Yc3(Yjw(YdTk stable))_ _ _ cmd C Prev SeqMark)as Mem;pose proof(in_map YdTm _ _ Mem)as Sig;rewrite Shapes in Sig;assert(Eq:YdTm cmd=YdTn stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdTq stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End QSH.
Module Qaga.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbA Qav QaAE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition YdTu(p:prog 64):bool:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false|panLang.Break|panLang.Continue|Primitive _ _ _=>false|_=>negb(avoids_exception tag(fun _=>false)p)end.
Hypothesis table_closed:forallb(YaF YdTu allowed)(functions guestAst)=true.
Local Lemma YdTv {F} (f:funname)(vs:list(panSem.v 64))b ls rt: (fun _:funname=>false)f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YDq tag F b.
Proof. discriminate 1. Qed.
Lemma YdTw {F}(x:prog 64*state 64 F):code(snd x)=Yi ->excludes_site YdTu allowed(fst x)=true ->forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(YOh _ _ _ _ Step)).
- exact(YJ _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step)).
- exact(YAN _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag(fun _=>false)p=true ->False).
{ intros Safe;exact(@Yzr tag(fun _=>false) (@YdTv)F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn[excludes_site YdTu]in Q;rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _)as[vs|]in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _ _)in E|]|];discriminate E].
- destruct(eval st e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ B).
- destruct(evaluate(p1,st))as[[res|]u]eqn:L.
+injection E as -> <-;exact(Desc _ _(seq_left_run _ _ _)_ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)_ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)_ R)].
all:exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto))_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res as[| | | |val|label exn|event]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k name]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)u)as D.
destruct o as[[dst[[caught[binding body]]|]]|];try solve[injection E as -> ->_;exact(D B)].
destruct(bool_decide(label=caught))eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> ->_;exact(D B)].
destruct(FLOOKUP(eshapes st)label)as[shape|]eqn:Sh;[|discriminate E].
destruct(_&&_)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
+destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T)_ Tail).
+injection E as -> ->_;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Ent)_ B).
Qed.
End Closed.
End Qaga.
Module QT0.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qhl QbL QagY.
Definition YXi high:=RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End QT0.
Module Qagb.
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
Import QaD QT QU Qbe Qec Qh4 QQ Qax QN Qlp Qae Qad Qbb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma YdTx {F}(s t:state 64 F)hp rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->let next:=Yab hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yy/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ YdV s t(w2n hp)56.
Proof.
intros M H Hi Run next;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&Args&Look&Alloc&Tail& ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdX en z(n2w 56)val(proj1 M)eq_refl Alloc)as(base&Ptr&Grow&Top& -> &Mem&G)end.
change(Yn s base)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in*.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(YaE copy(panLang.Return(Var Local(strlit "b")))b last rv eq_refl Tail)as(u&Write&Ret).
assert(Cb:code b=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:Ya b(strlit "b")hp)by(unfold b;apply YaT).
destruct(Qh4.copy_call_range b u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia)Write)as(Lu&Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YB0 copy eq_refl b u _ Cb Write)).
assert(Ku:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold Ya in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as<- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s|+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End Qagb.
Module Qagc.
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
Import QT QQ QN Qae Qad Qbb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagb.
Definition YdTy {F}(s t:state 64 F)(floor next:word 64):=globals t=globals s|+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma YdTz {F}(s t:state 64 F)hp rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->let next:=Yab hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yy/\YdTy s t hp next.
Proof.
intros M H Hi Run next;destruct(YdTx s t hp rv M H Hi Run)as(R&B&G&Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End Qagc.
Module Qagd.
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
Import Qagc Qbc QaD QT Qaan QU QQ Qac QJ Qab Qfn Qbk QN Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YdU0 {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Y02,s)=(None,t) ->Ya t(strlit "a")hp/\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yy/\YdTy s t hp(Yab hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc&ls&rt&rv&z& (vs&A&L&NZ) &Body&Frame&Bind).
assert(Fn:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdTz en z hp rv M H Hi Body)as(-> &Bound&G&W)end.
split;[unfold Ya;rewrite Bind;cbn[YE9];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(Yj t)=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(Yj t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma YdU1 {F} root(start b fin:state 64 F)hp rv:mapped start ->reached root start Yd36 b ->Yn b hp ->w2n hp<=w2n Yy ->evaluate(Yd36,b)=(Some(panSem.Return rv),fin) ->exists mid post,reached root start YxN mid/\ evaluate(YxN,mid)=(Some(panSem.Return rv),post) /\Yj fin=Yj post/\clock fin=clock post/\ YdTy b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yy/\ memaddrs mid=memaddrs b/\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(YaE Y02 YXS b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdU0 b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached root start YXS u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUI _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YxN st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached root start YxN mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd38 st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdTy b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End Qagd.
Module Qage.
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
Import QaD QT Qaan Qagd QaP QQ Qac Qaf QJ Qab Qfn Qbk QN Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Definition YdU2 {F} root(start:state 64 F)body(P Q:state 64 F->Prop):=forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition YdU3 {F}(frame:heap_assertion)(s:state 64 F):=holds frame(memory s) /\exists hp,Yn s hp/\owned_below frame hp/\w2n hp<=w2n Yy.
Lemma YdU4 {F} root(start mid post:state 64 F)frame rv:mapped start ->YdU2 root start commit_body(YdU3 frame) (fun s=>holds frame(memory s)) ->reached root start YxN mid ->YdU3 frame mid ->evaluate(YxN,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Ydi mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yak mid _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
change(holds frame(memory(Yj u)));rewrite Frame;exact Kept.
Qed.
Theorem YdU5 {F} root(start:state 64 F)frame:mapped start ->YdU2 root start lookup_body(fun s=>holds frame(memory s)) (YdU3 frame) ->YdU2 root start commit_body(YdU3 frame) (fun s=>holds frame(memory s)) ->YdU2 root start credit_body(fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YdU1 _ start b fin hp rv M Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&_).
assert(Ready:YdU3 frame mid).
{ split;[exact(YbCJ frame hp(memory b)(memory mid)W Owned Live)|].
exists(Yab hp(n2w 56));split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(YdU4 _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(Yj t)));rewrite End;change(holds frame(memory(Yj fin)));rewrite Finish;exact Kept.
Qed.
End Qage.
Module Qagf.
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
Import QaD QT Qaan QU Qagd Qage Qaa QaN QaP QQ Qac Qaf QJ Qab Qfn Qbk QN Qdz Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Definition YdU6:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition YdU7:=match YdU6 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdU8:=match YdU7 with Seq _ q=>q|_=>Skip end.
Definition YdU9:=match YdU8 with Seq _ q=>q|_=>Skip end.
Lemma YdUA {F}(s t:state 64 F)hp off value frame:mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->holds frame(memory t) /\globals t=globals s/\Ya t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(Ybm _ _ _ _ E)as(L&G).
split;[|split;[exact G|unfold Ya;rewrite L;exact A]].
apply(holds_local frame(memory s)(memory t));[|exact Live].
intros x Cell;refine(Ys6 s t _ _ _(w2n hp)M(Ybg _ _ _ _ A)_ E x _).
- rewrite Yo by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem YdUB {F} root(start:state 64 F)frame:mapped start ->YdU2 root start(Yh guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->YdU2 root start(Yh guestFn_get_account) (fun s=>holds frame(memory s))(YdU3 frame) ->YdU2 root start(Yh guestFn_modify_state_commit)(YdU3 frame)(fun s=>holds frame(memory s)) ->YdU2 root start clear_body(fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "destroy_storage")args)YdU6 s t rv eq_refl Run)as(u&Invoke&Tail).
destruct(Ydi s u None(strlit "destroy_storage")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(Yj u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start YdU6 u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&_).
assert(Fn2:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ AtU)Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE Y02 YdU8 b fin rv eq_refl Rest)as(c&Copy&Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdU0 b c hp Mb H Hi Copy)as(Ac&Range& (G&W)).
assert(Lc:holds frame(memory c))by(exact(YbCJ frame hp(memory b)(memory c)W Owned Lz)).
assert(AtC:reached root start YdU8 c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaE(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))YdU9 c fin rv eq_refl Writes)as(d&Zero&More).
pose proof(w2n_lt(Yab hp(n2w 56)))as Limit.
destruct(YdUA c d hp 0 _ frame(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Owned Lc Zero)as(Ld&Gd&Ad).
assert(AtD:reached root start YdU9 d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaE(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))YxN d fin rv eq_refl More)as(mid&Hash&After).
destruct(YdUA d mid hp 48 _ frame(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Owned Ld Hash)as(Lm&Gm&_).
assert(At:reached root start YxN mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:YdU3 frame mid).
{ split;[exact Lm|];exists(Yab hp(n2w 56));split;[unfold Yn;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(Yj t)));rewrite End;exact(YdU4 _ _ _ _ _ _ M Commit At Ready After).
Qed.
End Qagf.
Module QRH.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qav Qhf QaM Qdu Qhl QbL QagY Qaga.
Definition YdUC:=map strlit["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition YdUD:=map strlit[
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition YdUE(f:funname):=existsb(fun k=>bool_decide(f=k))YdUD.
Example checked_receipt_family:forallb(YaF(YdTu(strlit "EvmErr"))YdUE)(functions guestAst)=true/\ forallb YdUE YdUC=true.
Proof. vm_compute;split;reflexivity. Qed.
End QRH.
Module Qh1.
Import Base Classical.
Import panLang.
Import panSem.
Import QJ Qaq QaM Qbo QWD Qbp QY.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition YdUF(p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=forall site u f args b ls rt,reached q t site u ->YN site f args ->QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma YeX p(s:state 64 F)site u f args b ls rt:reached p s site u ->YN site f args ->QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma Y7m mark p(s:state 64 F):YdUF p s(before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&_)];[contradiction|inversion Edge]].
all:try solve[eapply YeX;[exact At|exact Here|exact Enter]].
all:destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[YN]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all:first[eapply reached_trans;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)] |eapply reached_trans;[eapply reached_child;[constructor|apply seq_left_run]|eapply YeX;[exact Tail|exact Here|exact Enter]] |eapply reached_trans;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)] |eapply reached_trans;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply YeX;[exact Tail|exact Here|exact Enter]] |eapply reached_trans;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End Qh1.
Module Qagg.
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
Import QT QaP Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation Yp9:=(Yh guestFn_get_account).
Definition after_optional:=match Yp9 with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qagg.
Module Qagh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QbP QaW QcC Qav Qax Qae Qad QU Qc7 QbF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QF8 Qdo Qdr Qea Qe9.
Lemma scoped_sole_parent {F} root mark parent(wrapper u:state 64 F)q:YqC mark parent ->excludes_site(Yip mark(Yjw mark))(fun _=>true)root=true ->mark root=false ->collect_sites(Yjw mark)root=[] ->code wrapper=Yi ->reached root wrapper q u ->mark q=true ->exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygi mark _ _ D P root wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Visit Here)as I.
unfold YeM in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbNX(Yjw mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YdUG {F} root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycv6 name n seq in YqC mark seq ->YqC seqmark bind ->excludes_site(Yip mark(Yjw mark))(fun _=>true)root=true ->excludes_site(Yip seqmark(Yjw seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaF allocmark Qc7.writer_family)(functions guestAst)=true) ->collect_sites(Yjw mark)root=[] ->collect_sites(Yjw seqmark)root=[] ->YD7 root=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Ykg(Ylf floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(YpQ allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycv6 in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,YeA in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdX st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
End Qagh.
Module QE2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qav QDl QHb Qcr Qan QG QhS QQ Qbv QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkD QlY Qag Qd8 Qc7.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition YdUH f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(YaF Ybpn YdUH)(functions guestAst)=true/\ excludes_site Ybpn YdUH query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdUI {F}(s:state 64 F)(base:word 64):=w2n YG<=w2n base/\ Yb6 s Yc1 Yc0 YG.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->keeps_key k YU7 Ybe=true/\keeps_key k YU7 Yb4=true/\YbLG k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem YdUJ {F}(start wrapper ret:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybe wrapper ->evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->YdUI ret base.
Proof.
intros M B Enter Run;pose proof(YJ _ _(proj1 M)_ _ Enter)as C.
destruct(Yzc _ _ _ C Run)as(out&V&Hp&_);unfold ValWord in V;injection V as<-.
destruct(YdIn start wrapper base M B Enter Hp)as(Floor&Layout).
destruct(Layout _ _(reached_root _ _))as(St&Pad&Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G&_&T);exact(Yap _ _ T(Ybe,wrapper)C G _ _ Run). }
split;[exact Floor|unfold Yb6;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.
Lemma YdUK p:hash_site p=true ->p=YLz.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F&A) &N) &H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End QE2.
Module Qagi.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ QhS Qav Qxq QcY Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGD QRH QkD Qks Qag ProtectedGlobal Qc7.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Example lookup_nibble_arguments:forallb(YaF Ybov YdUE)(functions guestAst)=true/\ excludes_site Ybov YdUE query=true/\keeps_key YaG Ytq Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qagi.
Module Qs6.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM Qbo QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YAb {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
Import Qgv.
End Qs6.
Module QUC.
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
Import QN QT QU QZ QaI QaN Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ7 QQ Qae Qad Qh4 Qbb Qrl QaB.
Definition YdUL:=match Yh guestFn_lst_push with|Dec _ _ _(Dec _ _ _(Seq(If _ yes _)_))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.
Theorem YdUM {F}(s t:state 64 F)l hp count:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w count) ->Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->evaluate(YdUL,s)=(None,t) ->Yl t l 0=panSem.Word hp/\Yl t l 16=panSem.Word(n2w(count*2)) /\ (forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdUL Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);destruct(YcVC s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u&Copy&Stores);destruct(split_normal _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w 8) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);destruct(copy_call_range b u dst src len hp(8*count) (proj1 Mb)Np Len ltac:(change(w2n(Yab hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Copy)as(Loc&Keep)end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbQ u v _(Var Local(strlit "np"))_ hp(Ybg u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybm _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);destruct(YbQ _ _ _ _ _ _(Ybg v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yl;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yl;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcU;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybm _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QUC.
Module Qagj.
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
Import QN QT QU Qam QZ Qa1 QaI QaN Qnc Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QUC QaD.
Theorem YdUN {F}(s t:state 64 F)l hp count rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w 8)%w/\Yl t l 0=panSem.Word hp/\Yl t l 8=panSem.Word(n2w(count+1)) /\Yl t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) -> (forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w 8:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YtB s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YtB one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YdUM entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(YcV _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbQ _ _ _ _ _ _(Ybg g _ l(n2w 8)Lg) (Ybg g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybm _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yl u l 0=panSem.Word hp).
{ unfold Yl;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YtB u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
Theorem YdUO {F}(s t:state 64 F)l hp count rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w 8)%w/\w2n hp+16*count<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) -> (forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(YdUN s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr&_&_&_&Span&Keep);auto.
Qed.
End Qagj.
Module QQV.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvY QQ Qae Qad Qbb Qrl Qaa Qagj QaP.
Definition YdUP(l hp:word 64)(count:N):footprint:=fun a=> (exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/ (w2n hp<w2n a+8/\w2n a<w2n hp+8*(count+1)).
Definition YdUQ(l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma YdUR {F}(s:state 64 F)l data hp count cap P:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w cap) -> (count<cap ->YiA P(YdUQ l data(n2w count))) -> (count=cap ->w2n hp+16*count<=w2n Yy ->YiA P(YdUP l hp count)) ->YcNG s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=YML s l)in*.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcNE en z l data(n2w count) (n2w cap) (n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &_&Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(YdUO en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> &Span&Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,Yo by(pose proof(w2n_lt Yy);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End QQV.
Module Qgi.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvY QQ Qae Qad Qbb Qrl Qagj QaP.
Definition Yfa {F}(s:state 64 F)l data count cap:=Yl s l 0=panSem.Word data/\Yl s l 8=panSem.Word(n2w count) /\Yl s l 16=panSem.Word(n2w cap).
Theorem YdUS {F}(s t:state 64 F)l data hp count cap rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->Yfa s l data count cap ->evaluate(Yh guestFn_lst_push,YML s l)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in rv=ValWord(base+n2w count*n2w 8)%w/\Yfa t l base(count+1)capacity/\ (spare=false ->w2n hp+16*cap<=w2n Yy).
Proof.
intros M Hp Limit Size Fit(Base&N&Cap)Run;cbn zeta;set(en:=YML s l)in*.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcNE en t l data(n2w count)(n2w cap)(n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &Count&Keep).
split;[reflexivity|split;[|discriminate]];unfold Yfa;rewrite<-word_add_n2w;split;[|split;[exact Count|]];unfold Yl;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(YdUN en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> &B&C&K&Span&_).
unfold Yfa;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qgi.
Module Qwy.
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
Import QN QT QaP Qad Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qav Qhf QaM Qdu Qhl QbL QagY QSH.
Definition YdUT(out base:word 64)bytes:= (w2n base+bytes<=w2n out \/w2n out+96<=w2n base) /\w2n base+bytes<=w2n Yy.
Example push_excludes_heap_writers:forallb(YaF YdTl Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qwy.
Module Qagk.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qbv QdR Qbg Qa7 QaW Qby Qag Qbb.
Definition YdUU:=outside_names(map strlit["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:forallb(cut_entry Yea Ybir YdUU)(functions guestAst)=true/\ Yfu Yea Ybir YdUU QG.entry_call=true/\ Yfu Yea Ybir YdUU Ybe=false/\ keeps_key sk_key Ydx Ybe=true/\ keeps_key sk_key Ydx Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdUV {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ybe en ->exists st,reached QG.entry_call start YeH st/\reached YeH st Ybe en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed&Init&Bad&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End Qagk.
Module Qagl.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb.
Import Qc7 ProtectedGlobal.
Definition YdUW(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "htab_set") |DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get") |_=>false end.
End Qagl.
Module Qagm.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU Qet Qef QaZ QN QT Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdUX:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition YdUY:=panLang.RStruct[YdUX;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdUZ:=panLang.RStruct[loc "start";loc "w"].
Lemma YdUa {F} g val(s t:state 64 F)buf w ret:Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "w")w ->evaluate(Seq(If g(Seq(StoreByte YdUX val)(panLang.Return YdUY))Skip) (panLang.Return YdUZ),s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(YuE _ _ _ _ Run)as R.
cbn[YdUZ eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as<-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb9U _ _ _ _ _ _ Body)as(u&Put&R).
pose proof(YuE _ _ _ _ R)as E;pose proof(Yb9V _ _ _ _ Put)as L.
left;cbn[YdUY YdUX eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
- destruct(Ya2 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u YdUY);[destruct(_<=?_)|];discriminate Bad.
Qed.
Import Parameters.
Definition YdUb(buf:word 64)(yes no:exp 64)ret:Prop:=yes=YdUY ->no=YdUZ ->64<=w2n buf ->exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd/\ ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End Qagm.
Module Qagn.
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
Import QN QT QU QQ Qbb QfL Qax Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA QfL.
Import Parameters.
Import Qa7w QagE Q7T QagF QdL QagI QzO.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA Qa1.
Definition YdUc:=While(Cmp asm.Less(loc "i")(loc "n"))YdSP.
Definition YdUd {F}(s t:state 64 F)base:=mapped t/\exists next,Ya t(strlit "q")next/\ base<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t base.
Theorem YdUe {F}(s t:state 64 F)q:mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdUc,s)=(None,t) ->YdUd s t(w2n q).
Proof.
intros M Q Fit;apply(YbnV(fun u=>YdUd s u(w2n q))_ YdSP).
- reflexivity.
- intros;assumption.
- intros u v(Mu&p&P&Bound&G&Old)Run.
destruct(YdSc u v p Mu P(proj2 Bound)Run)as(next&N&Range&Gv&Mem).
split;[exact(YI _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition YdUf:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem YdUg {F}(s t:state 64 F)dst ret:mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->evaluate(Yh guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->exists size,1<=size/\w2n dst+size<=heapEnd+49/\ret=ValWord(n2w size) /\globals t=globals s/\older_words s t(w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q&z2&Read&Run3& ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybg _ _ _ _ Du)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&_&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YdUc YdUf,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(YdA YdUc YdUf head z3 ret(fun a b w E=>YfF YdUc eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yo;lia).
destruct(YdUe head v base M Q ltac:(lia)Loop)as(Mv&endp&E&Bound&Gv&Mem).
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybf(strlit "dst")YdUc eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&R& ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdSL entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> &G&W).
set(size:=YkD(n2w payload)+payload)in*.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yml _ _ _ _ _ Result R)as(-> & ->).
pose proof(YbHa(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End Qagn.
Module Qago.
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
Import QN QT QU QQ Qbb QZr Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QagF QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qagn Qef Quu.
Definition YdUh:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma YdUi {F} g val yes no(s t:state 64 F)buf ret:Ya s(strlit "start")(buf+n2w 1)%w ->evaluate(Seq(If g(Seq(StoreByte YdUh val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->globals t=globals s/\older_words s t(w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb9U _ _ _ _ _ _ Body)as(u&Put&R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YdUh=Some(ValWord buf))by(unfold YdUh;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YF5 _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_&Gl&W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(Ya2 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition YdUj:=YPh(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition YdUk:=YPh(strlit "encode_logs")[loc "p";loc "logs"].
Lemma YdUl {F}(s t:state 64 F)p:mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(YdUk,s)=(None,t) ->exists size,Ya t(strlit "w")(n2w size) /\1<=size/\w2n p+size<=heapEnd+49/\globals t=globals s/\older_words s t(w2n p) /\ forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdUg entry z p val M D Fit Run)as(k&Lo&End& -> &G&W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qago.
Module Qagp.
Import Qagm.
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
Import QN QT QU QaD QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q22.
Import Parameters.
Import Q22 QagF QagG QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qagn Qago.
Definition YdUm(g yes no:exp 64):prog 64:=Seq YdUj(Seq(YdSW "p" "p")(Seq YdUk(Seq(YdSW "p" "p") (Seq(YdSY "start" "p")(Seq(If g(Seq(StoreByte YdUh(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem YdUn {F}(s t:state 64 F)buf p g yes no ret:mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->evaluate(YdUm g yes no,s)=(Some(panSem.Return ret),t) ->YdUb buf yes no ret/\ (globals t=globals s/\older_words s t(w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaE YdUj _ _ _ _ eq_refl Run)as(a&Bloom&Rest).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Rest)as(b&Inc&Tail).
destruct(YdSN s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n&Wa&N&End&Ga&A&La).
unfold YbHi in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YdSX "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in*.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yo;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaE YdUk _ _ _ _ eq_refl Tail)as(c&Logs&Rest2).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Rest2)as(d&Inc2&Tail2).
assert(Ma:mapped a)by exact(YI _ _ _ _ Bloom M).
destruct(YdUl b c pb Ma B ltac:(lia)Logs)as(k&Wc&K&Bound&Gc&C&Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdSX "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in*.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yo;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yo;lia).
destruct(YaE(YdSY "start" "p")_ _ _ _ eq_refl Tail2)as(e&Compact&Tag).
destruct(YdSM d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YI _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
split.
{ intros -> ->Floor.
destruct(YdUa g(loc "tx_type")e t buf(n2w h)ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists(buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(YdUi _ _ _ _ e t buf ret Se Tag)as(Gt&W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End Qagp.
Module Qagq.
Import Qagm.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaA.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QaA.
Import ast.
Import Qae QagL QaS7 Qad Qcr QaP QaY QagM QagN QagO Qagp.
Definition YdUo:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition YdUp g y no:=DecCall(strlit "bloom")One(strlit "alloc")[Const(n2w 256)] (Seq YdUo(YdUm g y no)).
Lemma YdUq {F}(s t:state 64 F)hp buf p st pad front g y no ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->evaluate(YdUp g y no,s)=(Some(panSem.Return ret),t) ->YdUb buf y no ret/\ (forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(Ycd1 s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b&fin&Mb&L&Mem&Hb&Room&Top&Body&Last&_&G).
destruct(YaE YdUo _ _ _ _ eq_refl Body)as(u&Call&Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:Yb6 b st pad front)by(unfold Yb6 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YI _ _ _ _ Call Mb).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Bloom&_& ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
destruct(YdUn _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result&_&W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(YdSn entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End Qagq.
Module Qagr.
Import Qagm.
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
Import QN QT QU QaD QQ Qbb QZq QZr Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QaZ QagF QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp Qagq QagJ Qago.
Definition YdUr n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition YdUs g:=If g(YdUr 1)(YdUr 128).
Lemma YdUt {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->evaluate(YdUs g,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdUr n,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p)).
{ intros n E;destruct(Ya2 _ _ _ _ E)as(u&Put&SetW);destruct(YcZ _ _ _ _ SetW)as(v& [= <-] & ->).
destruct(YF5(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L&G&W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn[YdUs evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma YdUu {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(YdUs guard)(Seq(YdSW "p" "p") (Seq(YPh(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(YdSW "p" "p")(YdUp g yes no)))).
Theorem YdUv {F}(s t:state 64 F)buf hp st pad front guard g yes no ret:mapped s ->Yn s hp ->w2n buf<=w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->YdUb buf yes no ret/\ (forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n Yy+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yo;lia).
destruct(YdA(YdUs guard)_ _ _ _(fun a b w E=>YfF(YdUs guard)eq_refl a b _ E)Run)as(u&Status&Tail).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Tail)as(v&Advance&Tail2).
destruct(YdUt s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdSX "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yo;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaE(YPh(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x&Word&Tail3).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Tail3)as(y&Inc&Scope).
assert(Both:evaluate(Y1p(loc "cumulative_gas"),v)=(None,y))by(exact(YdUu _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YI _ _ _ _ Status M).
destruct(YbEp v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yo;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybf(strlit "start")(Y1p(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yn y hp)by(unfold Yn;rewrite Gy';exact H).
assert(Layout:Yb6 y st pad front)by(unfold Yb6;rewrite Gy';exact S).
destruct(YdUq y t hp buf _ st pad front g yes no ret(YI _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qagr.
Module QVJ.
Import Qagm.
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
Import QN QT QU QQ Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qa1.
Import ast.
Import Qae QagL QaS7 Qad Qcr QaP QagM QagN QagO Qagp Qagq Qago Qagr Qbc Qv9.
Definition YdUw:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition YdUx k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition YdUy:=panLang.RStruct[YdUh;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdUz:=panLang.RStruct[loc "start";loc "w"].
Theorem YdV0 {F}(s t:state 64 F)hp st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->YdUb hp YdUy YdUz ret/\ (forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&_&Look&Bound&Alloc& ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Bound M).
assert(Hb:Yn b hp)by(unfold Yn;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b YdUw=Some(ValWord w)).
{ destruct(Ybc _ _ _ _ _ _ _ _ Alloc)as(vs' &pc' &ls' &sh' &val' &mid' &last' &A&_).
change(OPT_MMAP(eval b)[YdUw]=Some vs')in A;cbn[OPT_MMAP]in A;destruct(eval b YdUw)as[x|]eqn:E;[|discriminate A].
destruct(YbDB b YdUw x eq_refl E)as(w& ->);exists w;reflexivity. }
destruct Size as(size&Sz).
destruct(Ycd1 b last(strlit "buf")YdUw _(w2n size)hp ret Mb Hb Fit(w2n_lt size)ltac:(rewrite n2w_w2n;exact Sz)Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&_&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb6 c st pad front)by(unfold Yb6 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start&z&Read&Run1& ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybg _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Read&Run2& ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybg _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w&z2&_&Fields& ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YdUx "succeeded")(YdUx "tx_type")YdUy YdUz,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(YdUv head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia)Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem YdV1 {F}(s t:state 64 F)hp st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(YdV0 s t hp st pad front ret M H Fit S Run)).
Qed.
End QVJ.
Module Qags.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb.
Import Qav Qc7 ProtectedGlobal.
Import QVJ QaP.
Definition YdV2(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(YaF YdV2 Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End Qags.
Module Q5D.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import QA4 Qa5 Qhf QaM Qdu Qbb Qaf QY QcC Qh1 QkD QaP Qav.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition YdV3(p:prog 64):=match p with|Seq(Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global k;Const n]);_]_) =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16) |_=>false end.
Definition YdV4 f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:forallb(Yrn YdV3 YdV4)(functions guestAst)=true/\ forallb(YaF(Yip YdV3(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YdV3 query=true/\excludes_site(Yip YdV3(fun _=>false))(fun _=>true)Yb4=true/\ YdV3 Yb4=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdV5 {F}(start caller en:state 64 F):code start=Yi ->reached QG.entry_call start Yd4 caller ->reached Yb4 caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YJ _ _ C _ _ Root)as Cc.
destruct(Ygi YdV3(fun _=>false)YdV4 Decl Parents Yb4 caller en query Cc Good Off At Mark)as(p&u&Visit&_& [Bad|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root(Y7m YJD Yd4 caller p u f args query ls rt Visit Here Enter)).
Qed.
End Q5D.
Module Qagt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaq QhS QG QU Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QBI Qgv Q5D QaM.
Lemma YdV6 {F}(s:state 64 F)args b ls rt dst:code s=Yi ->Ya s(strlit "a")dst ->YN Yws(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
End Qagt.
Module Qagu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbp QbH QbD Qdu Qaj Qaq.
Section LeafPrefix.
Variables(leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else if mark p&&leaf_mark p then true else match p with|Dec _ _ _ b=>leaf_prefix_check b|Seq a b=>leaf_prefix_check a&&leaf_prefix_check b&&(excludes_site mark allow b||Ye8 leaf callee a) |If _ a b=>leaf_prefix_check a&&leaf_prefix_check b|DecCall _ _ f _ b=>allow f&&callee f&&leaf_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yej root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcR root start P p f args.
Hypothesis closed:forallb(YaF mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall(s u:state 64 F)q,~child_run p s q u.
Theorem YdV7 p:leaf_prefix_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _ C Safe At);congruence];try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end; [apply andb_true_iff in Marked as(_&Childless);destruct(Ya5 _ _ _ _ At)as[(_& ->)|(x&u&Edge&_)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);try discriminate Check;destruct(Ya5 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(YfB _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaU mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(YzC root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Paid) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
+eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qagu.
Module QAP.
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
Import QN QT QQ Qaj QaP Qad QaI Qaa Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qdo QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qaj Qaq QbA QkD Qak Qac QgF Qbb Qaf.
Import Qav Qdo Qc7 Qdr ProtectedGlobal Qea QaeZ.
Import QE2 QVJ QRH Qag Qcr Qan QT0 QaP QagY Qags Qbc Qyy Qaga Qagu QbD Qdu QaI Qam Qgn QDW.
  Definition YdV8(p:prog 64):=match p with panLang.Store _(RField i(Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0||N.eqb i 1)|_=>false end.
Definition YdV9 f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48] |_=>false end.
Definition YdVA p:=counter_store p||YdV8 p||arithmetic_read_only Y0q p.
Definition YdVB f:=Y0q f||YUD f||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:forallb(YaF YdV8 YdV9)(functions guestAst)=true/\ leaf_prefix_check YdV8 YdV8 YdV9 YdVA YdVB Yb4=true/\ YdV8(panLang.Store(YR6 false)(YXi false))=true/\ YdV8(panLang.Store(YR6 true)(YXi true))=true/\ keeps_key(strlit "bo")Yn6 Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdVC p:counter_store p=true ->exists n o args,p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n[0;8;16;48].
Proof.
unfold counter_store;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n&In&Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:YdV2(Yh guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:Ybj6(Yh guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdVD {G}(u:state 64 G)args ls rt err v:code u=Yi ->QJ.entry_call u(strlit "encode_receipt")args(Yh guestFn_encode_receipt)ls rt ->evaluate(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed&Roots).
assert(Member:YdUE(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(YeP _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(YdTw _ _ Closed(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))Cu Good err v E).
Qed.
Lemma YdVE {G}(s u:state 64 G)a e v:code s=Yi ->reached Yb4 s(panLang.Store a e)u ->YdV8(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn[YdV8]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(YdTb s u receipt_first _ _ v C At eq_refl V).
- exact(YdTb s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:Ykg(Ylf(w2n out+96))s.
Hypothesis Sponge:YdUI s out.
Hypothesis Front:w2n YG<=w2n bo.
Lemma YdVF p:counter_store p=true ->Yej Yb4 s field_word p.
Proof.
intros K u r v At Live W _.
destruct(YdVC p K)as(n&o0&l0& -> &In).
assert(Small:n<=48)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold field_word in*;rewrite<-Live.
pose proof(YdJ u(strlit "bo")bo n Name)as A;unfold YfH in A.
set(e:=Op o0 l0:exp 64)in*.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yxx u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbQ _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia.
Qed.
Lemma YdVG(x y:state 64 F):Yx y=Yx x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma YdVH a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out/\w2n YG<=w2n a.
Proof. intros ->;rewrite Yo by lia;lia. Qed.
Lemma YdVI p args:YN p(strlit "lst_new")args ->YcR Yb4 s field_word p(strlit "lst_new")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YJ _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb4 s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(YpQ _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re list_entry_marked)as(hp&Heap&Low&Limit).
unfold field_word in*;rewrite(YdJY en v hp r(bo+n2w 32)%w(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(YdVH _ eq_refl);lia)E).
exact Live.
Qed.
Lemma YdVJ en:reached Yb4 s(Yh guestFn_encode_receipt)en ->FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge(strlit "keccak_st")ltac:(cbn;auto))as(_&Q&T)|destruct(fixed_receipt_sponge(strlit "keccak_pad")ltac:(cbn;auto))as(_&Q&T)];exact(proj2(Yai _ _ T _ s _ en(proj1 M)Q Re)).
Qed.
Lemma YdVK en:reached Yb4 s(Yh guestFn_encode_receipt)en ->Yb6 s Yc1 Yc0 YG ->Yb6 en Yc1 Yc0 YG.
Proof.
intros Re(S&P&Rest);destruct(YdVJ en Re)as(K1&K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma YdVL en:reached Yb4 s(Yh guestFn_encode_receipt)en ->exists hp,Yn en hp/\w2n out+96<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros Re;destruct(YpQ YdV2 Yb4 s en(Yh guestFn_encode_receipt)_ receipt_encoder_observed(proj1 M)receipt_heap_track Floor Re encoder_entry_marked)as(hp&H&Low&Hi).
exists hp;auto.
Qed.
Lemma YdVM en v rv:reached Yb4 s(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(YdVL en Re)as(hp&H&Low&Hi).
pose proof(YdVK en Re(proj2 Sponge))as Actual.
destruct(YdVH _ eq_refl)as(Top&Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(YdV1 en v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E(bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in*;rewrite Same;exact Live.
Qed.
Lemma YdVN p args:YN p(strlit "encode_receipt")args ->YcR Yb4 s field_word p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YJ _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb4 s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YdVM _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdVD u args ls rt err v Cu Enter E).
Qed.
Lemma YdVO p f args:YUD f=true ->YcR Yb4 s field_word p f args.
Proof.
intros Div;unfold YUD in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YJ _ _(proj1 M)_ _ At)as Cu.
pose proof(YeP YdJS YZF division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*.
unfold field_word in*;rewrite<-Live.
refine(YhE b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YdVP: (forall p args,YN p(strlit "create_ether")args ->YcR Yb4 s field_word p(strlit "create_ether")args) -> (forall p,YdV8 p=true ->Yej Yb4 s field_word p) ->forall high u,reached Yb4 s(panLang.Store(YR6 high)(YXi high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed&Check&Low&High&_).
refine(YdV7 YdV8 YdV8 YdV9 YdVA YdVB Yb4 s field_word YdVG _ _ Closed _ Yb4 Check s _ u(proj1 M) (reached_root _ _)Init At _).
- intros p Leaf;unfold YdVA in Leaf;destruct(counter_store p)eqn:K;[exact(YdVF p K)|].
destruct(YdV8 p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only Y0q p=true)in Leaf;cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(YdD _ YdJR p Leaf w v r(YJ _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(YdVG w v Data Live).
- intros p f args Allow Here;unfold YdVB in Allow.
destruct(Y0q f)eqn:R.
{ intros w b ls rt r v Aw Live(vs&A&L&Tick)Ev Good.
pose proof(YJ _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(YdJR f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(YdVG _ v Data Live). }
destruct(YUD f)eqn:Dv;[exact(YdVO p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn[orb]in Allow;apply existsb_exists in Allow as(k&In&Ek);apply bool_decide_spec in Ek;subst f.
cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Create p args Here).
+exact(YdVI p args Here).
+exact(YdVN p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.
Definition YdVQ:=forall a e w dst,reached Yb4 s(panLang.Store a e)w ->YdV8(panLang.Store a e)=true ->field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma YdVR:YdVQ ->forall p,YdV8 p=true ->Yej Yb4 s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in*;rewrite<-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;injection E as _<-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity].
destruct(YdVE s w e e0 val(proj1 M)At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbQ _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem YdVS: (forall p args,YN p(strlit "create_ether")args ->YcR Yb4 s field_word p(strlit "create_ether")args) ->YdVQ ->forall high u,reached Yb4 s(panLang.Store(YR6 high)(YXi high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(YdVP Create(YdVR Dest)). Qed.
End Field.
End QAP.
Module Qagv.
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
Import QN QT QaP Qh5 Qeg QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf Qdu Qhl QbL QagY QT QN QJ QhS Qbb QaP Qgv QaM QaMl.
Import ProtectedGlobal Qc7.
Import words alignment.
Import QT QN QJ QhS QaP Qc7 Qhf QaM Qdu Qbb.
Import alist.
Import option.
Import QT QaP QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YdVT(frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a/\w2n a+8<=hi.
    End Qagv.
