From Candidate Require Import ProofBatch0085 ProofBatch0095 ProofBatch0098 ProofBatch0097 ProofBatch0096 ProofBatch0100 ProofBatch0103 ProofBatch0090 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0070 ProofBatch0034 ProofBatch0007 ProofBatch0001 ProofBatch0062 ProofBatch0055 ProofBatch0081 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0047 ProofBatch0065 ProofBatch0002 ProofBatch0013 ProofBatch0102 ProofBatch0099 ProofBatch0080 ProofBatch0093 ProofBatch0094 ProofBatch0076 ProofBatch0023 ProofBatch0022 ProofBatch0067 ProofBatch0073 ProofBatch0014 ProofBatch0021 ProofBatch0036 ProofBatch0058 ProofBatch0083 ProofBatch0035 ProofBatch0084 ProofBatch0032 ProofBatch0057 ProofBatch0012 ProofBatch0066 ProofBatch0045 ProofBatch0077 ProofBatch0011 ProofBatch0003 ProofBatch0018 ProofBatch0043 ProofBatch0056 ProofBatch0092 ProofBatch0040 ProofBatch0086 ProofBatch0051 ProofBatch0089 ProofBatch0064 ProofBatch0046 ProofBatch0044 ProofBatch0078 ProofBatch0101 ProofBatch0071 ProofBatch0026 ProofBatch0004 ProofBatch0053 ProofBatch0052 ProofBatch0028 ProofBatch0037 ProofBatch0020 ProofBatch0061 ProofBatch0029 ProofBatch0063 ProofBatch0038 ProofBatch0005 ProofBatch0041 ProofBatch0079 ProofBatch0069 ProofBatch0072 ProofBatch0059 ProofBatch0068 ProofBatch0074 ProofBatch0060 ProofBatch0049 ProofBatch0075 ProofBatch0010 ProofBatch0088 ProofBatch0009 ProofBatch0042 ProofBatch0050 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module Qbnq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QCm QBv QfZ QEb Q9A Qbca QO0 QbgL QbgK Qdl Qbmt Qbmo QbZ2 QSf QE5 Qas QZ QT QU Qli Qan Qap Qah QaE Qf8 Q6b QQ Qba QYW Qac Qai Qaq QJ QaU QbR Qab QY QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem create_account_band ws input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->YcA bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->YsE x z ws bs.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycp bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgiH h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y3D s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yet en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgwQ input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhE x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgwX input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qbnq.
Module Qbnr.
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
Import SourceSemantics.
Import extra.
Import Ast.
Import Qbdc QCm Qbdi Qbnq Qbdh QbcU QBv QXZ QblM Qbek Qbdb QTg Qb8m QbnE QbU8 Qe5 QbWw QbcG Q18 QyT QbX9 Q9A QO0 QbdI QbdE Qbgd QbgL QbgI Qdl QEF QWb QbZA QHf Q7X QbnD QbnL QbZ2 QbZ3 QSf QL7 QE5 Qbdr Qbe6 QEU QLV Qas QZ QT Qag Qkq Qli Qaw QdX Qb1 QdM Qwr Qan QaF QbQ Qap QbJ QaG Qft QbD Qah Qzs QaE QaV QoL Qfp QbFL QcB Q6b Qbo Qql QdJ QmL QaM QQ QaH Qba Qbu Qf2 Qac Qai Qb4 Qct Qaq QJ Qab Qaj QY QmQ QN QG Qaz Qae Qar Qad Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Ygyf x z hp top:fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out(ws&item&labels&Work&PW&Placed&Loc&Cache&Gap0&Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb Out Floor(proj1 Work)Before After Rows Cache)as(NewRows&NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(Yhg x z ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&q&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
pose proof(Ydo x hp q(fresh_old _ _ _ _ Out)H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.
Theorem Ygyg h early second:mapped h ->YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3T(creation_cut early second)h(fun x=> ((Ylt s x bs tx msg fence first ev rec watch/\ Has x/\YwM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ Ylc bs pl rows n bo arr tx log buf msg fence first x/\YmS s x ev msg) /\ Yad x ev/\YZ x) /\record_words s x rec).
Proof.
intros M Steps;apply(Ygai _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgaX early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydo x hp q H Q)as ->;exact Bound. }
destruct(YgbT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
exact(conj(conj(conj Wz(conj(Ygyf _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
Section ScanCreateStoragePrefix.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygyh input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yj h=Yj s ->evaluate(QbdE.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ye0 ev rec watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec/\ YtD start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Out:YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YgbY s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygbx Ygbz).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaf _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaf _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(Ygyg s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Ygxh start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgaY s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YgxQ start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YJ q f args).
{ destruct early;[exact(Yg4 YOB _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygeg s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgiI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(YrM s x z rec Rx W)|].
destruct Lx0 as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(Yg4 YjM _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ygxi start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End ScanCreateStoragePrefix.
Section ScanCreateStorageSetup.
Section Setup.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygyi input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yj h=Yj s ->evaluate(creation_prefix second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YaC s ev rec tail ->Yn s hp ->w2n hp<=scratchStart ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yfn bs tx msg fence first s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\YCU s pre ev rec/\ Yfn bs tx msg fence first pre/\ YtD start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev(proj1 Chain))as Target.
destruct Init as(a0&b0&Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):Ykw s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Ye0 ev rec' watch ->Yfq ev rec' watch ->cellP s ev rec' watch(memory s watch) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QEF.record_words s pre rec' /\YtD start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(Ygyh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkK s ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep&LayoutPre).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i).
{ intros i[<-|I];[exact Msg|].
refine(YZp s pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(Ygi9 s pre ev rec tail root stack bs tx msg fence first Chain Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y6o _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End ScanCreateStorageSetup.
Section ScanCreateStorageDispatch.
Definition Ygyj(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE s ev rec ->YcA bs tx msg fence first s ev ->Yqc s ev rec -> (exists tail root stack,YaC s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjM(YEp second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->reached(creation_body second)h Yby en ->Y47 u en mid y r ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YCU s pre ev rec ->Yfn bs tx msg fence first pre ->Q pre ->evaluate(Yby,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgjG en mid ev bs tx msg fence first o ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y).
Theorem Ygyk op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->Ygyj start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtD start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(Ygxm start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(Ygyi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(YRt h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YBE _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yox bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YgxQ start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiU pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(Ygyh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YRT _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(YgjH en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End ScanCreateStorageDispatch.
End Qbnr.
Module Qbns.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QbfW QbcI QyV QHf Qa4 QsU Qb1 Qap QaO QbEF QQ Qf2 QvD QN QbEK.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(Ywf 184 "create_gas")(Seq YqQ YLr).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygyl(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->refund_path s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Ywf 184 "create_gas",s)=(None,u) /\ evaluate(YqQ,u)=(None,v) /\evaluate(YLr,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaG(Ywf 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG YqQ _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YH2(Ywf 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2 _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
pose proof(YggW s u ev rec Fr Gap St A)as X.
pose proof(YgXq ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(refund_trans s u t _(refund_trans u v t _ _)).
- refine(refund_scratch _ s u _ A _(proj2(proj2(proj2(proj2(proj2(proj2 X))))))).
intros;rewrite(proj2(Ybr _ _ _ _ A));reflexivity.
- refine(refund_scratch _ u v _ B _(proj2(proj2(proj2(proj2(proj2(proj2 Y))))))).
intros k _;exact(YbU k _(YbM k 3)(YqQ)ltac:(vm_compute;reflexivity)u v None(proj1 Mu)B).
- refine(refund_stack _ v t ev rec 2 r reject_push_effect(YI _ _ _ _ B Mu)Fr(proj1(proj1(proj1 Y)))C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End Qbns.
Module Qbnt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QbcY QWa QbdH QXZ QbcI QHf Qgu Qkq Qb1 Qap QGj Qbo QQ Qfx Qab QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygym(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) -> (Yuw ev rec s t/\refund_path s t) \/YgYm s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(YgYn _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s), (f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
pose proof(YHl ev rec s u Eq St)as A.
assert(Check:Yeo(effect_function YcN 1)YfYc=true)by(vm_compute;reflexivity).
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
pose proof(YgXn ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A))Rej Fl)as B.
split.
- exact(YvR ev rec s u t A(YvR ev rec u last t B(YHl ev rec last t Exit(proj1(proj1 B))))).
- exact(refund_trans s u t(YEd s u Eq) (refund_trans u last t(refund_stack _ u last ev rec 1 _ Check Mu Fr(proj1(proj1(proj1 A)))Rej Fl) (YEd last t Exit))).
Qed.
Lemma Ygyn(u en mid t post last:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaX r ->Y47 u en mid t r ->Yj mid=Yj last ->Yuw ev rec post last ->refund_path post last ->YaE t ev rec/\refund_path post t.
Proof.
intros M Fr Gap Flow Out E A Path.
split;[exact(proj1(proj1(Ygag u en mid t post last ev rec r M Fr Gap Flow Out E A)))|].
refine(refund_trans post last t Path _).
destruct Out as[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)].
- exact(YEd last t(eq_trans Exit E)).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
pose proof(YHl ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(YI _ _ _ _ Run M).
exact(refund_trans last v t(YEd last v E) (refund_trans v w t(refund_stack _ v w ev rec 1 _ started_tail_checked Mv Fr(proj1(proj1(proj1 B)))Tail Flow) (YEd w t Exit))).
Qed.
End Qbnt.
Module Qbnu.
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
Import Qbf QCm Qbae Q9A Qbca Qbmt Qbmo QE5 Qas QT QU Qan Qap Qah QaE QQ Qba Qac Qai QJ QaU QbR Qaj QY Qnc QaR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Ygyo ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in 88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YsE en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yji en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YVb x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(optional_band input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first D Sys At U P B(N.le_trans _ _ _ Time T)Work Sponge target Tk Bk eq_refl Low End(proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
intros q Lo Hi;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(Keep q Lo Hi)].
Qed.
End Qbnu.
Module Qbnv.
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
Import SourceSemantics.
Import extra.
Import alignment.
Import Qjr QCm Qbcb QbeD QbcY Qbcq QFf QWa QbcX QSI QfZ QFY QbcI Qe5 QbcG QyT QEb Q9A Qbca Qbgj Qdl QEF QHf Qbco Qbnu Qbmt QbnD QbnL Qbmo QEU Qas QZ QT QU Qkq QeY Qb1 Qan Qap Qah Q7k QaE Qf8 QaY QQ Qba Qka QYW Qac Qai QJ QaU Qab Qaj Qbv Qae9 QY Qnc QaR QN QG Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanCreationSenderStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygyp input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys Yby en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YK6 en x ev ->reached Yby en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycp bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->YtD start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in YtD start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YK6 pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YK6;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgdL s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 pre ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique pre ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhg pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:YsE g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia)High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgwQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yji en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
destruct(YlJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgwX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End ScanCreationSenderStorage.
Section ScanCreationWarmStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygyq(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YyJ x(load_table(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YsG,x)=(None,t) ->YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtD start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(YkK x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YsG in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnJ p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnJ extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(YgxQ start z(set_locals(locals x)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(Ygxj start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a YnJ p l sh _ M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I(ex_intro _ ca(conj Arg Safe))Layout)).
Qed.
Definition Ygyr(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Ygg u/\Yj u=Yj post/\ evaluate(YsG,u)=(None,w) /\reached after_sender post YgYx w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ YtD start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgYx,w)=(o,final) /\Yj last=Yj final.
Theorem Ygys(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YyJ post(load_table(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->YtD start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgYm post last o ->Ygyr start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(YgZ1 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yil _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:YyJ u(load_table(memory u)ev 168)ca).
{ change(YyJ(Yj u)(load_table(memory(Yj u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exact(Ygyq start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call(YgxQ start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End ScanCreationWarmStorage.
Section ScanCreationAliveStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygyt(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YWE v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ YtD start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YWE,v)=(o,final) /\Yj last=Yj final.
Theorem Ygyu input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygyr s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygyt start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&_&High& (owns&R&Own) &Run&Exit).
destruct(YgZ3 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgZN input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr Al(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:YsE en z ws bs).
{ exact(Ygyo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr Al Low Top Work(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(YtD start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhg w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhE z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End ScanCreationAliveStorage.
Section ScanCreationDeployStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygyv x z ev:YH ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr(G&D&B&W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia].
Qed.
Definition Ygyw(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YIm v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\YtD start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YIm,v)=(o,final) /\Yj last=Yj final.
Theorem Ygyx start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygyt s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\YtD start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\Yuw ev rec v last/\refund_path v last) \/Ygyw start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZd ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YUd post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yuw ev rec v final).
{ refine(YgXo ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto. }
split;[|exact(refund_trans v final last(Ygyv v final ev Fr(conj G(conj D(conj B W))))(YEd final last Exit))].
exact(YvR ev rec v final last Back(YHl ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YUd post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Ygxh start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Ygyv v u ev Fr Move)Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End ScanCreationDeployStorage.
End Qbnv.
Module Qbnw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD Qju QCm Qbcz Qe5 Q9A Qbd7 Qbmo QE5 Qbd6 QEU Qas QT QU Qan Qap QaE QnM QQ Qai QJ QaU Qnu QY QaJ QN Qau Qkc QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem Ygyy ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbV o ws item kb bs pl rows n bo arr tx log builder msg fence first ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->YsE en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(w&q&items&Work&_&Placed&_&Original&_).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(Yk9 o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(YjX input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgaH input ctxt s0 k en z lower ws hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
intros q L T;apply(window_low _ _ _ _ _ _ Out);[exact L|lia].
Qed.
Theorem Ygyz ws(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsE s t ws bs.
Proof.
intros M RM Q A Run Low End.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/ (b=ws/\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
pose proof(proj2(YgZw s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)ws)as Keep.
intros q L H;apply Keep;split;[exact L|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qbnw.
Module Qbnx.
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
Import Parameters.
Import SourceSemantics.
Import extra.
Import QbfR QCm Qbcq QFf QWa Qbae Qbd4 Qbcx Qbnw Qe5 QbcG QyV QyT Q9A Qbca Qdl Qbcv Qbmt Qbd8 Qbnv QbnD QbnL Qbmo QbdB QEU Qas QZ QT QU Qkq Qb1 Qan Qap Qah QaE QQ Qba QYW Qac Qai QJ QaU Qab Qaj Qfv QY QaR QN QG Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanDeployAccountStorage.
Definition Ygz0:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Ygz0.
Proof. reflexivity. Qed.
Theorem Ygz1 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->YtD start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in YtD start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yh guestFn_account_deployable)en Ygz0 x/\Ya x(strlit "addr")target/\ Held x/\C x/\YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(Ygz0,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgZp input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order eq_refl Al(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhE mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhg en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb e bs tx msg fence first target(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(YgwX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End ScanDeployAccountStorage.
Section ScanDeployChecksStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygz2(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post Ygz0 x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(Ygz0,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem Ygz3 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygyw s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygz2 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgZs w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygz1 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(YgxQ start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YUd w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End ScanDeployChecksStorage.
Section ScanCollisionStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygz4(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\YtD start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem Ygz5 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca ->Ygz2 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygz4 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\YsE x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Band&Keep).
refine(conj(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhE a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygyz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)La Read)as(Held&Hb&Lb).
pose proof(Ygyy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YUd x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End ScanCollisionStorage.
Section ScanCreationNonceStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygz6(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycp bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\YtD start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem Ygz7 start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycp bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygz4 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygz6 start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YggO x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YggR u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YUd p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Ygxh start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Ygyv p en ev Fr G)Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymd bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End ScanCreationNonceStorage.
End Qbnx.
Module Qbny.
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
Import SourceSemantics.
Import extra.
Import Ast.
Import alignment.
Import Qjr Qlu Qju QI5 QCi QbfW Qbns QCm QWa QbdG Qbdm QXZ Qbdo QfZ QblL Qbfj Qbnt Qbdq Qbl5 Qbl6 Qzv QTg Qbcu Qhe Qe5 QbcG Q18 QyV QbfU QMm QyT QEb Q9A Qbca Qbgj Qbgk Qdl QbZ Qbcv Qbmt Qbgi Qbnr Qbnv Qbnx QbnD QbnL Qbmo QbOK Q06 QqS QEU Qas QZ QT QDz QU Qaw Qhh Qb1 Qwr Qan Qvo QaF Qaa QbQ Qap QbJ QaG Qft Qah Qyf QaE Qf8 QaV QbFL QcB Qbo QQ Qba Qbu QYW Qac Qai Qb4 QJ QaU Qab Qaj QY QaR QN Qkc Qc5 QG Qaz Qih Qae Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanNonceReadStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygz8 input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycp bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycp bs tx msg fence first u addr/\Live ev rec a u/\YtD start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfz g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgZp input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yft g ev rec St)as(sp&Sp&Low&Cap).
destruct(YgjU input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgSS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygo g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(YgMW input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YggV x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZo s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhE x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycp bs tx msg fence first u addr).
{ apply(YgB z u _ _ _ _ _ addr Keep).
apply(Ymd bs tx msg fence first g z addr Preserve).
exact(YgB x g _ _ _ _ _ addr(Ya0 x g _ _ _ _ _ E)Mode). }
assert(Ready:YtD start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhg x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:YsE g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgwQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgwX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End ScanNonceReadStorage.
Section ScanNonceCommitStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygz9 input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YE bs)+64<=w2n log ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtD start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycp bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->YtD start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y8J u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ykt input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:Ynu tx addr \/Yci u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(YgyJ u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_&_&_&_&_&_&Band).
assert(Step:forall w q labels,Ycm s w bs ->QbOK.Yhz bs pl bo tx log msg fence labels q ->Qvo.YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->YbV s w q kb bs pl rows n bo arr tx log builder msg fence first ->Qvo.YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels/\ YbV t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(Yk9 s w bs q(proj1 Cs)Pl)as(Low&Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb M0(reached_trans _ _ _ _ _ _ Site Path)Low Top Gap0 Order High After(conj RM(conj Index(conj Floor All)))K(Rows labels Rs)(Cache w q kb Cs)Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl(proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt&Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(Yhg u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(Yk9 s ws bs item(proj1 Cx)Placed)as(Low&Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End ScanNonceCommitStorage.
Section ScanNonceStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgzA(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaE after ev rec/\ YtD start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ You u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycp bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YgzB input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ygz6 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->exists hit,YgzA start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(Ygz8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(Ygz9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgjX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfr u t after bs tx msg fence first Keep(Ya0 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yd0 t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeG t after ev rec Data St)|].
split;[exact(YgxQ start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QMm.YlR(Yj t)(Yj after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgX t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgB u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End ScanNonceStorageExit.
Section ScanCreationStorageWarm.
Definition YgzC(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>YtD start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->Ygh1 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycp bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Yqc after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaC after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y).
Theorem YgzD op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YgzC start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygyj start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold Ygyj.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Ygyp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygym _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(Ygxh start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygae h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydo prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgcD h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgcH h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(Ygyu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(Ygys s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm))as Alive.
destruct(Ygyx s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(Ygxh start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycp bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(Ygz3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(Ygz5 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(Ygz7 s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YgzB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YggX after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygyl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(Ygxh start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygh3 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YVY _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgcJ _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YqU s after ev rec _ _(proj2(proj2 Chain)) (proj1(Yra _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End ScanCreationStorageWarm.
End Qbny.
Module Qbnz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QfZ QGK Qzv QbnV QbnX QDs QbnY Qdl QbZ Qbmo Qbnf Qas QZ QT QcS Qca QcK Qil Qan Qaa Qap QaG Qah QbP QQ QbF Qac Qai Qy5 Qaf QJ QbR Qab QY QN Qc5 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma creation_child_band ws sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->w2n YG<=w2n ws ->FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws) ->YsE pre entry ws bs ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Ready final/\YsE pre final ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Band Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(Ygy9 pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya0 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yghk input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:YsE pre p ws bs)by(intros q L H;rewrite(f_equal memory E:memory p=memory entry);exact(Band q L H)).
pose proof(transfer_switch_band ws sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Floor Top Work Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as KeepBand.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit Act Fr Low Front ltac:(rewrite G;exact World))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YfuO input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ intros q L H;rewrite(KeepBand site s args b ls rt Reach Here Enter outcome t Call Good q L H);exact(Initial q L H). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbnz.
Module Qbo0.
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
Import QCi QfZ QGK Qbl5 Qbl6 Qzv Qbnm Qbnj QDs Qbni Qdl QbZ QE5 Qbnk Qas QZ QT QcS Qca QcK Qil Qan Qaa Qap QaG Qah QaE QbP QQ QbF Qac Qai Qy5 Qaf QJ Qab QY QN Qc5 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YoI origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YgzE sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Step final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgyS origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya0 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yghk input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(YgyV origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as KeepLayout.
refine(proj2(YgyU pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YgyX pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Layout Before After))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YfuO input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbo0.
Module Qbo1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qbfj Qbfn Qyi QIU QyV QbZ QZ Qhw QT QU Qb1 Qap Qbk QQ Qac QJ Qab QY Qnc QN Qbb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgzF(a stop t:S)ev rec ca sender bs tx msg fence first o r:mapped a ->Ygh1 t r stop o ->evaluate(nonce_tail false,a)=(o,stop) ->YrA o ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Ya a(strlit "sender_address")sender ->Ya a(strlit "contract_address")ca ->Yci a bs tx msg fence first ca ->exists sp fp m en fin child,Yj t=Yj fin/\ ((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child) /\ reached(nonce_tail false)a(Yh guestFn_start_child)en/\ YrA child/\evaluate(Yh guestFn_start_child,en)=(child,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\Yiz en YfL/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals a|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl a ev 168/\Yl en m 160=Yl a ev 176/\ (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) /\ Yci en bs tx msg fence first ca/\ FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros Ma Return Run Flow Fr Gap Stack Sender Ca New.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yggi a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygh8 x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Ma Next)as Msite.
destruct(YghA site last m sp fp ca o(proj1 Msite)Cm Ms Fs Cs Flow Tail)as(en&fin&child&Into&Frame&Msg&Kind&Mark0&Mem0&Start&Size&Contract&Scalar&Call&Back&Result).
exists sp,fp,m,en,fin,child.
destruct(Return fin child(eq_trans End(eq_trans Exit Back))Result)as(Final&Outcome).
refine(conj Final(conj Outcome(conj(reached_trans _ _ _ _ _ _ Next Into)(conj _ _)))).
{ destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]. }
refine(conj Call(conj Msg(conj Kind(conj Contract(conj Mark0(conj Mem0(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
unfold Yl;rewrite(f_equal memory Frame:memory en=memory site),(f_equal globals Frame:globals en=globals site).
refine(conj Gl(conj From(conj To(conj A(conj B(conj Outside(conj _(conj Sp Fp)))))))).
refine(Yca site en bs tx msg fence first ca(Ya0 site en _ _ _ _ _ Frame)_).
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yji a site bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Qbo1.
Module Qbo2.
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
Import QD4 Qju QfZ QQ0 QbmB QblM QTg QbfU QD8 QbZ Qbmt Qbmo QFa QbOK Q06 Qas QT QU Qan Qvo QaF Qah Qtt Qyf QaE QQ QbF Qba Qac Qai QJ QaU QbR Qab Qaj QY QN Qc5 QG Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YgzG input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->YsE s t ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaP _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycb s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya0 s g bs tx msg fence first E)as Pass.
pose proof(Yca s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ygux input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(Yc2 s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs) (YcV s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycb s u bs tx msg fence first)by(intros X H;exact(proj1(Yv4 z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Ykt input ctxt initial k d _ u D Sd(reached_trans _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof Ru as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof New as(R&Index&Ord1&All).
destruct(YgyJ u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)R Index Ord1 All Order K Before After J Cap A(or_intror(Yca s u _ _ _ _ _ _ Pass Key))Body)as(_&_&_&_&_&_&Early).
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Key)as Kg.
destruct(YlJ g bs tx msg fence first ca Kg(proj1(proj2 Tg)))as(Tk&Bk).
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
pose proof(YgwX input ctxt initial k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first ca val D M0 Sys(reached_trans _ _ _ _ _ _ Sub Visit)U P Base Span(proj1 Tg)Work Floor Tk Bk Arg Get ltac:(lia))as Band.
destruct Live as(p&_&_&_&Hp&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold Yn in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
intros a Low Top.
rewrite(f_equal memory End:memory t=memory last),Early by lia.
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite(Band a Low Top),(f_equal memory E:memory g=memory s);reflexivity.
Qed.
End Qbo2.
Module Qbo3.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaB QfZ QbZ Qbfc QZ QT QU QQ Qab Qaj Qau Qc5 Qat QaT Qae QbE Qa0 QcU QaA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YgzH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaG created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yqg in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yo stored=Yo row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yo stored))in Stored;change(Yl s tx 56=Word(Yo row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ymj s mid 56 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yo row))by(change(Yl(Yj en)tx 56=Word(Yo row));rewrite Entry;exact Cell).
pose proof(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yh6 s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgUf en bs tx msg fence first addr created_row hp row(Yca s en bs tx msg fence first addr(Ya0 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(Yggr en fin bs pl rows n bo arr tx log builder msg fence first hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi Query Me T K V Body)as(Last&Frame).
intros a Low High.
change(memory(Yj mid)a=memory(Yj s)a).
rewrite Exit,<-Entry.
refine(Frame(n2w 88)(w2n bs+80-88)a _ _).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qbo3.
Module Qbo4.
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
Import QD4 Qju Qbo2 QfZ QblL QbmA Qvv Qbo3 QbmC Qbfu Qbgn Qbfw Qbmo QFa QbOK QE5 Qbnb Qas QT Qan Qvo QaF Qah Qyf QaE QQ Qba Qac Qai QJ QbR Qab QY QN Qc5 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgzI input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->Rows z/\Cache z/\YsE s z ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yj y=Yj x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(Yc2 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R) (YcV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(Ykt input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(YgtU bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(Ygh0 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Yguw c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Yca c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
destruct(Yguy input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf&Cf).
destruct(Frame f z F Rf Cf)as(Rz&Cz).
refine(conj Rz(conj Cz _)).
pose proof Ra as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof Ta as(R&Index&Ord&All).
destruct(YgyG a b bs pl rows n bo arr tx log builder msg fence first ret Ma R Index Ord All Order K Before After J Cap Done)as(_&_&_&_&_&Clear).
pose proof(YgzH c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as Marked.
pose proof(YgzG input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as Nonce.
intros q Low Top.
rewrite(f_equal memory F:memory z=memory f),(Nonce q Low Top),(f_equal memory E:memory e=memory v).
rewrite(Marked q ltac:(lia)Top),(f_equal memory B:memory c=memory b),(Clear q ltac:(lia)),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End Qbo4.
Module Qbo5.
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
Import QD4 QYN Qju QCi QfZ Qbnz Qbo0 Qbfb QGk QbgD Qbg3 QGl Qbo1 Qbg2 QGM Qbfu Qbo4 QbmJ Qbl5 Qbl6 Qzv Qhe Qe5 QbWw Q18 QyT Qxd Qbgn Qdl QbZ QbnD Qbny Qbmo QFa QbOK QbWs Qbnh QEU Qas QZ Qhw QT Qag QU Qb1 Qan Qvo QaF Qaa QbQ Qap Qbk QbJ QFc QaE QQ Qba Qbu Qj1 Qac Qai Qb4 QzN QJ QaU Qab Qaj QY Qnc QN Qkc Qc5 QG Qaz Qae Qbb Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanCreationGuardStorage.
Theorem YgzJ input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->YtD boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yj t=Yj z ->YtD boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->YtD boot t bs pl rows n bo arr tx log buf address msg fence first lo kb/\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Ycm a ws bs ->Yhz bs pl bo tx log msg fence L item ->YbN a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbV a ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ycm t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Yk9 a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbH _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(YgzI input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(Yj6 boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- destruct Result as(Rz&Cz&Band).
refine(conj(Yc2 z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz) (conj(YcV z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(Yhg a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia)Top);apply Outside;lia. }
split.
- destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt&Ct&Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra&Ca).
pose proof Stored as(w&q&_&_&_&Pa&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa(proj1 Gap)Ra Ca)as(Rt&Ct&_);exact(conj Rt Ct).
Qed.
End ScanCreationGuardStorage.
Section ScanCreationGuardDispatch.
Definition YgzK(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycp bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaE a ev rec/\YaE z ev rec/\ Yqc a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaC a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ YtD start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtD start last bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YgzL op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YgzK start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgzC start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YgzC.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgzF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YghC a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YghW en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgvB input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YgzJ input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yghp a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Yggn en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(YgxQ start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(YeG z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(YgxQ start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfL ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Contract]|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgB a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yji a en bs tx msg fence first owns R(YbH _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End ScanCreationGuardDispatch.
Section ScanCreationLaunchStorage.
Local Transparent Yi guestAst evaluate.
Lemma YgzM:forallb(fun k=>forallb(Qag.entry_ok k Yd2F)(functions guestAst) &&Qag.keeps_key k Yd2F(Yh guestFn_frame_open))Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem YgzN input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YtD boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycs s ->YgzK boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YgzK.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yghf Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:You z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya0 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yr3 ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YgzM key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YoI s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgyN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YgzE z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:YoI s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbH _ _ _ _ At);exact(YbH _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb(YXS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Good E0)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct Stored as(ws&item&L&Work&PW&Placed&Loc&Prefix&_).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(Yhg z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(Yk9 z ws bs item(proj1 Prefix)Placed)as(Bot&Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[Yr3 List.In];auto 8).
destruct Prefix as((_&_&_&_&_&N0&_) &_);exact N0. }
assert(Band0:YsE z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old1&fresh1&warm1&_&_&Lim1&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End ScanCreationLaunchStorage.
End Qbo5.
Module Qbo6.
Import Qup Qb4 QbWx QbnA QbnB QbnD QbnR Qbnp Qbnr Qbny Qbo5 QbU8 Q1J QbgI QbWw QeD QmW QbWs QbS Qa3.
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
Import extra.
Import alist.
Import QbmR QbWx QbWw Qeb QbSK QA1 QbgI Qbbl QbjD QbmX Qbn6 Qbn8 QE5 QbWs QbmU Qas QT Qaw QZl Qcs Qan FrameIterationWork Qa3 Qcj QaE QoL Qbp QaP QQ QaH Qba Qb7 Qai QJ QY QN Qgn QG Qaz QdZ Qar.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\ Yfn bs tx msg fence first x/\YZ x/\YlF x/\FLOOKUP(globals x)YeE=Some(ValWord kb)).
Lemma YgzO input ctxt s0 k sys lower(x y:S):let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YE bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yis start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybe start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yaj bs tx ->lo<=w2n stop ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Valid x ->Layout y ->Boundary y ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<clock x ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->Yrj head lower ->G y ->YgxK x packet ->~cache_step x y pl bs msg ->YgxK y packet.
Proof.
intros main Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo Lt Past Credit Gy Clear NoCache.
destruct(YgxI start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb input ctxt s0 k sys lower x y Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo NoCache)as(pc&op&b&Pc&Fetch&Price&Kind&Site&LogDispatchBody&End).
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct Vx as(Lx&Gx&GoodX& (_&_&Joint) &ReadX&_).
assert(AtHead:YvN start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists lower,x;exact(conj(N.le_refl _)(conj Pr(conj On(conj Lt(conj eq_refl(conj Past Credit)))))). }
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a eq_refl Gx)as Ga.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y b(eq_sym End)Gy)as Gb.
pose proof(YgxQ start x a bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog eq_refl(YgxV start x bs pl rows n bo arr tx log buf address msg fence first packet kb Lx Clear))as Ca.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x a eq_refl GoodX)as GoodA.
pose proof(Yox bs tx msg fence first x a eq_refl ReadX)as ReadA.
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)a eq_refl Joint)as JointA.
assert(Placed:Ycs a).
{ destruct JointA as(_& (ev&rec&_&_&Fr&L&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj L(conj Gap St))). }
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _ Inside Site)as LogDispatchSite.
apply(YgxW start y bs pl rows n bo arr tx log buf address msg fence first packet kb).
apply(YgxQ start b y bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog End).
assert(Sponge:w2n YG<=w2n bs)by lia.
subst start.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(Ygxy(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root Path LogDispatchSite Time AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(Ygye(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root Path LogDispatchSite Time AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(Ygyk(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root Path LogDispatchSite Time AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(YgzD(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _ Path LogDispatchSite)Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(YgzL(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _ Path LogDispatchSite)Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(YgzN input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root(reached_trans _ _ _ _ _ _ Path LogDispatchSite)Time Sponge SP B80 AfterLog Ca GoodA Placed). }
lia.
Qed.
End Cleanup.
End Qbo6.
Module Qbo7.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnY Qhe QaXC QT Qag Qhp QU Qav QaoQ QaI QiY QaoR Qbs Qai Qep Qdf Qaf QJ QbR QxQ QaoN Qi6 QN Qat QG QcN QeV Qae Qak Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem constructor_cache_placement input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\ reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\w2n hp<=w2n Yy/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY out hp ws item/\YcO out hp/\ Ycm out ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU out ws bs lo hi/\Yot start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Ycor input ctxt s0 k sys D Sys)as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low&High&Forest&Registry).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yi)by exact(YN _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya3 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaR _ _(proj1 header_excludes_system)YgG(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup; [injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(YgG,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main end.
assert(At:reached QG.entry_call start YgG en)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(Yas _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(Ydt2 input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(YgG,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(Ycp9 input ctxt s0 k en last hdr si pl arr n ret lower D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(YcO last hp).
exact(YqT last last hdr hp BlockTable(proj1 Span)eq_refl eq_refl(fun _ _ _=>eq_refl)).
*split.
{ destruct(header_cache_placement input ctxt s0 k h D Site ws bs(proj1 Cache)Bs)as(l&r&Min&Placed).
exists l,r;split;[exact Min|].
pose proof Cache as(_& (_&Slot) &_&Gap&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as Space.
apply(Yr7 h out ws bs l r(Yo item)Placed Slot Gap).
intros a LowA HighA;exact(Keep a ltac:(lia)ltac:(lia)). }
exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
change(Yot start last ws lo hi).
exact(YGK start en last ws lo hi Registry Domain Endian(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qbo7.
Module Qbo8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbV QhL QaB Qbo7 QnY Qhe QaXC QT Qag Qhp Qaw Qav Qbk Qah Qa6 QaoR QQF Qbs QQ Qac Qai Qdf Qaf QJ QbR QxQ QN Qat QG QcN Qo3 Qjh Qjg Qae Q71 Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma placed_cache_frame {F}(s t:state 64 F)hp ws bs item:YbY s hp ws item ->Ycm s ws bs -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycm t ws bs.
Proof.
intros(_& (_&Slot) &_&Gap&Ready)(lo&hi&Min&Placed)Keep.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi(Yo item)Placed Slot Gap).
pose proof(proj2(Ydw s hp item(Yo item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
intros a L U;apply Keep;lia.
Qed.
Local Example constructor_hash_shape:Qhp.constructor_tail=Seq Skip YqJ.
Proof. vm_compute;reflexivity. Qed.
Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):reached Qhp.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->reached YqJ s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya3 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<-;exact Tail end.
Qed.
Local Example hash_prefix_retains_witness_pointer:keeps_key(strlit "ws")YmX YqJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:keeps_key(strlit "bs")YdE YqJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_versioned input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start YsF t/\ reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY t hp ws item/\YcO t hp/\ Ycm t ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU t ws bs lo hi/\Yot start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(constructor_cache_placement input ctxt s0 k sys lower D Sys Cut Prior Saved)as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&Registry).
assert(At:reached QG.entry_call start YqJ out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(YcrF start out sys hp lower M(Yaa _ _ _ D)At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ C hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YA4 out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(YqT t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame out t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Y4Z out t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YWz _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YGK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
Local Example versioned_prefix_retains_witness_pointer:keeps_key(strlit "ws")YmX YsF=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:keeps_key(strlit "bs")YdE YsF=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_validation input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yn2 t/\ reached Yn2 t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY t hp ws item/\YcO t hp/\ Ycm t ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU t ws bs lo hi/\Yot start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(placed_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&Registry).
destruct(YcrI start b sys hp M Vvh End Ab(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YN _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ C versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YA4 b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(YqT t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame b t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Y4Z b t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YWz _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YGK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End Qbo8.
Module Qbo9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB Qhe Qbo8 QaXC QT Qaw Qav Qah QiO QaoR Qbs Qmf QQ Qac Qai QBq QJ QbR QxQ QN Qat QG QcN Qdi QeV Qae Qak QaoS QaYE QaA Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example validation_digit_observer:Ydsy(Ylo "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example validation_digit_mark:Ylo "validate_header" Yn2=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_environment input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start Ypi out/\ reached Ypi out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\ YbY out hp ws item/\ YcO out hp/\ Ycm out ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU out ws bs lo hi/\Yot start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yaa _ _ _ D)as Base.
destruct(placed_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ydt0 start s(Ylo "validate_header")Yn2 M Base(YHD _ _ D)validation_digit_observer validation_digit_mark Visit)as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yn in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start s M Base Visit)as Scratch.
change(reached(Seq YKf Ypi)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)YKf _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YKf,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkD _ _ _ _ Normal). }
pose proof(YctT start en digits M At W)as Writes.
destruct(Ydt9 en mid _ fp sp digits ws bs item lo hi rv Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
pose proof(YWz _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
split.
{ apply(placed_cache_frame s mid _ ws bs item Cache Placed).
intros a L U;apply Keep;lia. }
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(Yot start mid ws lo hi).
refine(YGK start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qbo9.
Module QboA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB Qhe Qbo9 Qbo8 QcA QbY QaXC QT Qag Qbw Qaw Qi7 QiC Qav Qbk Qc6 Qbl Qah QaI QaoR QQF Qbs QeT QbN QQ Qac Qai Qdf Qaf QJ QbR QaS QxQ QY QN Qat QG QcN Qo3 QeV Qae Qak Qiz Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example environment_keeps_witness_pointer:keeps_key(strlit "ws")YmX(before_mark(Ylo "execute_block")Ypi)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_execute_suffix input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start YAn t/\ reached YAn t(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn t hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\ YbY t hp ws item/\ YcO t hp/\ Ycm t ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU t ws bs lo hi/\Yot start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yaa _ _ _ D)as Base.
destruct(placed_cache_at_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YctX start s lower M Base Prior Saved Visit ltac:(pose proof(Yas _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YctV _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdD _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaJ(w2n h)(globals t)).
{ rewrite<-G;refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylo "execute_block")Ypi,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycpl s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YA4 s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(YqT s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+split;[exact(placed_cache_frame s t h ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
*exact(Y4Z s t ws bs h lo hi Forest(proj1 P) (ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(YWz _ _ _ _ Cache)as Fit.
exact(YGK start s t ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
Theorem placed_cache_at_execute_body input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en hp ws bs item,reached QG.entry_call start Yjs en/\ reached Yjs en(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn en hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\ YbY en hp ws item/\ YcO en hp/\ Ycm en ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU en ws bs lo hi/\Yot start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(placed_cache_at_execute_suffix input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YpB YavI)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaR _ _(proj1 header_excludes_system)YavI _ _ sys(YfE _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QboA.
Module QboB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QboA Qhe Qbo8 Qi5 Qb9 QhY QaYH QbY QaXC QT Qag Qaw Qav Qbk Qah QaI QaoR QQF Qbs QbN QQ QaZP Qac Qai Qcc QJ QbR QaS QxQ QY QN Qat QG QcN Qo3 QeV Qae QjC Qar Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example execute_block_keeps_witness_pointer:keeps_key(strlit "ws")YmX Yjs=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_builder input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YwC b/\ reached YwC b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya1 start ws/\ YbY b hp ws item/\ YK3 b bo bo/\ Ycm b ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU b ws bs lo hi/\Yot start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yaa _ _ _ D)as Base.
destruct(placed_cache_at_execute_body input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya3 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yn s hp)in H.
change(YbY s hp ws item)in Cache.
change(YcO s hp)in Tab.
change(Yot start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached Yjs en Yaq s)by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq Yup(Seq Yq9 Ytm))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya3 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yup _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yq9 _ _ sys(YfE _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(Yup,s)=(None,?mid),Clear:evaluate(Yq9,?mid)=(None,?out) |- _=>set(output:=out)in*;destruct(Yctm s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)as(Out&Room&Pa&Oa&KeepTable);destruct(YcxP s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)as(_&BsClear&KeepClear)end.
assert(Ready:YK3 output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yac bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached Yjs en Ytm output)by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(YcxO _ output sys bo bo Mo Ready R4)as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YA4 s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
split;[exact(placed_cache_frame s b bo ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaJ(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(now rewrite BsFactory,BsClear).
exact(Y4Z s b ws bs bo lo hi Forest(proj1 P)Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(YWz _ _ _ _ Cache)as Fit.
exact(YGK start s b ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QboB.
Module QLd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QboB Qhe Qbo8 Qb8 Qi5 QhY QaXC QT Qag Qaw Qav Qah QaI QaoR QQF Qbs QfS QbN QQ Qac Qai QJ QbR QaS QxQ QgC QY QN Qat QG Qo3 QeV Qae Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.
Local Example builder_prefix_keeps_witness_pointer:keeps_key(strlit "ws")YmX YwC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_beacon input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya1 start ws/\ YbY b hp ws item/\ YK3 b bo bo/\ YVT b(w2n bo+88) /\ Ycm b ws bs/\ (exists lo hi,Ydt5 lo hi/\YsU b ws bs lo hi/\Yot start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(placed_cache_at_builder input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&Placed&fLo&fHi&WitnessLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Yctu start s lower M(Yaa _ _ _ D)Prior Saved Visit ltac:(pose proof(Yas _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)YPr _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfE _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YPr,s)=(None,?st)|-_=>set(b:=st)in*;pose proof(Yctv s b bo bo Ms A Layout Run)as Out;destruct(YcxS s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(Regions&lo&Low&_&BsKeep&Keep);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached YwC s YaM b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yn in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YA4 s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+split.
{ apply(placed_cache_frame s b hp ws bs item Cache Placed);intros a L U;apply Keep;lia. }
exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaJ(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Y4Z s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(YWz _ _ _ _ Cache)as Fit.
exact(YGK start s b ws fLo fHi Registry Dom Byte(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QLd.
Module QboC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QnM QQF QbR Qcr Qo3 Qc1 Qc7 QhW Qh9 Qcw Qai Qag Qav QG QJ Qaf QN QT QY Qae Qad QaXB QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example witness_decode_keeps_cache_pointer:keeps_key(strlit "ws")YmX after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgzP input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya1 start ws ->YbY en hp ws item ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ YbY last stop ws item/\ (forall lo hi,YHj en ws hp lo hi ->YHj last ws hp lo hi) /\ YZH start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YN _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(YjX input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
destruct(Yie after_block_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (after_block_read,en)Ce witness_decode_keeps_cache_pointer _ _ Run)as WsKeep.
assert(Wide:YZH start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YkW en last addr ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YA4 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(YcoP en last ws hp lo hi Forest WsKeep Keep).
Qed.
End QboC.
Module QboD.
Import Qas.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QboC QQF QbR Qcr Qo3 Qcx Qwo Qkt Qc7 QbO Qai Qag Qav QQ QG QaU QJ QN QT Qac QY Qah Qae Qa9 Qat Qau Qan Qab QU QaXB QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma YgzQ {F}(s:state 64 F)hp ceiling ws item:YbY s hp ws item -> (forall b len,YV item b len ->w2n b+len<=w2n ceiling) ->YbY s ceiling ws item.
Proof.
intros(Ws&Slot&Size&Older&Base&Key&Wide&Half&Ak&An&Ao&End&Shape)Bound.
pose proof(Bound(array_order(table_arrays_at item)) ((Yde(table_arrays_at item)+1)*8) (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))as NewEnd.
exact(conj Ws(conj Slot(conj Size(conj Older(conj Base(conj Key(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj NewEnd Shape)))))))))))).
Qed.
Lemma YgzR {F}(s t:state 64 F)hp ws item:Yj t=Yj s ->YbY s hp ws item ->YbY t hp ws item.
Proof.
intros Eq Own;apply(Ydt1 s t hp ws item);[| | | |exact Own].
- exact(f_equal(@memaddrs _ _)Eq).
- exact(f_equal(@be _ _)Eq).
- exact(f_equal(@memory _ _)Eq).
- exact(f_equal(@globals _ _)Eq).
Qed.
Local Example block_mark_keeps_cache_pointer:keeps_key(strlit "ws")YmX(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgzS {F}(s t:state 64 F)ws hp lo hi:Yj t=Yj s ->YHj s ws hp lo hi ->YHj t ws hp lo hi.
Proof.
intros Data Forest;unfold YHj in*.
rewrite(f_equal(@memory _ _)Data:memory t=memory s),(f_equal(@globals _ _)Data:globals t=globals s).
exact Forest.
Qed.
Theorem YgzT input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 st bs pl rows n bo arr tx log builder ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->Ya1 start ws ->YbY st bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->YbY last bs ws item/\ (forall lo hi,YHj st ws bs lo hi ->YHj last ws bs lo hi) /\ YZH start st last bs.
Proof.
intros D start Sys Visit Prior Saved Group Addr Low High Workspace Cache Older Run Cut.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Ms.
destruct(YqK block_lookup_tail st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Frame|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtWitness&Read&Exit)].
- split;[exact(YgzR st last bs ws item Frame Cache)|].
split;[|exact(Yd7n start st last bs Frame)].
intros lo hi Forest;exact(YgzS st last ws bs lo hi Frame Forest).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd40 en fin bs pl rows n bo arr tx log builder target v Me Ge Low High Key Mark)as(Active&Keep).
pose proof(YgzR st en bs ws item Entry Cache)as Input.
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (Yh guestFn_record_pre_state_read,en) (proj1 Me)block_mark_keeps_cache_pointer _ _ Mark)as WsKeep.
assert(OlderWords:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold YbE;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88.
lia. }
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply OlderWords;[|exact B].
pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(YA4 en fin bs bs ws item Input(N.le_refl _)Dom Byte WsKeep Words)as Cached.
assert(Cbefore:YbY before bs ws item)by(exact(YgzR fin before bs ws item Next Cached)).
destruct Active as(hp&old&fresh&H&_&Max&BsFit&TxFit&_).
assert(Hp:Yn before hp)by(change(Yn(Yj before)hp);rewrite Next;exact H).
pose proof(YaP _ _ _ _ AtWitness)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
destruct(YgzP input ctxt s0 k sys before done_ lower bs hp ws item rv D Sys(reached_trans _ _ _ _ _ _ Visit AtWitness)Prior Saved Hp ltac:(lia)Workspace Cbefore Read ltac:(lia))as(stop&_&_&Post&Preserve&Decoded).
split.
+exact(YgzR done_ last bs ws item Exit(YgzQ done_ stop bs ws item Post Older)).
+split.
*intros lo hi Forest.
apply(YgzS done_ last ws bs lo hi Exit),Preserve.
apply(YgzS fin before ws bs lo hi Next).
refine(YcoP en fin ws bs lo hi _ WsKeep Words).
exact(YgzS st en ws bs lo hi Entry Forest).
*refine(Yd7m start st en last bs(Yd7n start st en bs Entry)_).
refine(Yd7m start en fin last bs(Yd7o start en fin bs Dom Byte OlderWords)_).
refine(Yd7m start fin before last bs(Yd7n start fin before bs Next)_).
exact(Yd7m start before done_ last bs Decoded(Yd7n start done_ last bs Exit)).
Qed.
End QboD.
Module QboE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QboD Q7d QAo Q62 QQF QbR Qcr Qo3 Qcx Qc7 QbO Qai Qag Qav QG QJ Qaf QN QT Qae Qa9 Qat Qan Qab QU Qaz QaoW QacB QkP Qd5 QdK Qb8 QaXC QaXB QGZ QxQ QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Example system_keeps_cache_pointer:keeps_key(strlit "ws")YmX(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgzU input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->Ya1 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\ lower<=clock last/\ Ya st(strlit "addr")target/\ w2n(YE bs)+64<=w2n tx/\ 96<=w2n target/\ w2n target+24<=w2n bs/\ Ya6 st bs pl rows n bo arr tx log builder/\ YbY st bs ws item/\ Ya6 last bs pl rows n bo arr tx log builder/\ YbY last bs ws item/\ (exists result,Yj result=Yj last/\ Yd6L sys result fin target ret) /\ (forall lo hi,YHj sys ws bs lo hi ->YHj st ws bs lo hi/\YHj last ws bs lo hi) /\ YZH start sys st bs/\YZH start sys last bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Yd6N input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys Prior Saved Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Visit&Read&Enough&Addr&KeyEnd&Low&High&Active& (origin&Origin&Words) &Continuation).
pose proof Init as(hp&hlog&builder_base&buf&items&H&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Origin;rewrite Origin in H;injection H as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&Fits).
destruct(Words ltac:(unfold sourceBase in Base;lia))as(_&Dom&Byte&Keep).
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(YN _ _ C _ _ Sys)system_keeps_cache_pointer Visit))as WsKeep.
assert(Lo:88<=w2n ws)by(pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
assert(Cached:YbY st bs ws item).
{ refine(YA4 sys st bs bs ws item Cache(N.le_refl _)Dom Byte WsKeep _).
intros a A B;apply Keep;lia. }
pose proof(YgzT input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item D Sys Visit Prior Saved Active Addr Low ltac:(lia)Workspace Cached Older Read Enough)as(After&Preserve&OlderAfter).
assert(Sponge:w2n YG<=w2n bs).
{ pose proof Cache as(_&_&_&OlderRecord&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as Bound.
pose proof(proj1 Workspace);lia. }
assert(Time:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd6R input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D Sys Visit Prior Saved Active Sponge Addr Low ltac:(lia)Read Time)as Final.
exists st,last,rv,target,tx,log,builder;split;[exact Visit|split;[exact Read|split;[exact Enough|]]].
split;[exact Addr|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Active|]]]]].
split;[exact Cached|split;[exact Final|split;[exact After|split;[exact Continuation|]]]].
split.
- intros lo hi Forest.
assert(In:YHj st ws bs lo hi).
{ refine(YcoP sys st ws bs lo hi Forest WsKeep _).
intros a A B;apply Keep;lia. }
exact(conj In(Preserve lo hi In)).
- assert(Frame:YZH start sys st bs).
{ apply(Yd7o start sys st bs Dom Byte).
intros a Minimum Old;apply Keep;lia. }
exact(conj Frame(Yd7m start sys st last bs Frame OlderAfter)).
Qed.
Theorem YgzV input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bs pl rows n bo arr ws item,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj b/\ (first=sys \/Y09 Yk2 b Yof first sys) /\ sourceBase<=w2n bs/\ FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\ YHZ first bs pl rows n bo arr/\ w2n bs+80<=w2n(YE bs) /\Ya1 start ws/\ YbY first bs ws item/\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ (exists lo hi,Ydt5 lo hi/\YsU first ws bs lo hi/\Yot start first ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Yd6i input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&first&bo&arr&pl&rows&n&bs&Visit&At&Frame&Branch&_&Inputs&KeyOrder&Tables).
destruct(YdtE input ctxt s0 k sys lower D Sys Cut Prior Saved)as(c&hp&ws&owner&output&item&Other&_&_&_&Bs&Older&Workspace&Cache&_&_&lo&hi&SourceLow&Forest&Registry).
pose proof(YeT start c b C Other Visit)as Same;subst c.
pose proof(f_equal(@globals _ _)Frame:globals first=globals b)as Global.
assert(Bslot:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs)).
{ rewrite Global;exact(proj1(proj2 Inputs)). }
rewrite Global,Bs in Bslot;injection Bslot as<-.
pose proof Cache as(_&_&_&_&Ready&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as Bound.
exists b,first,owner,pl,rows,n,bo,arr,ws,item;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Branch|]]]].
split;[lia|split;[now rewrite Global|split;[exact Tables|split;[exact KeyOrder|split;[exact Workspace|]]]]].
split.
- exact(YgzR b first owner ws item Frame(YgzQ b hp owner ws item Cache Older)).
- split;[exact Older|].
exists lo,hi;split;[exact SourceLow|split].
+pose proof(f_equal(@memory _ _)Frame:memory first=memory b)as Mem.
unfold YsU,YHj in*;rewrite Mem,Global;exact Forest.
+refine(YGK start b first ws lo hi Registry(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _).
*exact(f_equal(fun x=>memory x ws)Frame).
*intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
Qed.
End QboE.
Module QboF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QboE QboD QkI QD1 QiI QCh QQF QbR Qcr Qo3 Qcx QbO Qcd Qaz Qdf Qai Qag Qav QQ QG QJ QN QT Qac QY Qah Qaw Qat Qan Qab QaXB QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example returning_get_code_keeps_cache_pointer:keeps_key(strlit "ws")YmX(Yh guestFn_get_code)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgzW input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n bs+80<=w2n(YE bs) ->Ya1 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists ready last tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready/\ evaluate(Yml,ready)=(Some(panSem.Return ret),last) /\ Yj fin=Yj last/\ clock fin=clock last/\ Ya6 ready bs pl rows n bo arr tx log builder/\ YbY ready bs ws item/\ (forall lo hi,YHj sys ws bs lo hi ->YHj ready ws bs lo hi) /\ YZH start sys ready bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(YgzU input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item D Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older)as(st&done_&rv&target&tx&log&builder&_&_&_&_&End&_&_&_&_&Group&After& (result&Frame&lookup&codefin&cv&AtCode&Code&Key& (ready&last&Ready&CodeFrame&Ext&Exit&Time) &Memory) &Preserve&_&OlderLookup).
assert(G:Ya6 result bs pl rows n bo arr tx log builder)by(change(Ya6(Yj result)bs pl rows n bo arr tx log builder);rewrite Frame;exact Group).
pose proof(YgzR done_ result bs ws item Frame After)as Cached.
pose proof G as(hp&old&fresh&Ptr&Al&Max&BsFit&TxFit&B&_).
destruct(Memory hp Ptr Max)as(next&Hn&Span&Ts&Dom&Byte&Keep).
pose proof(reached_trans _ _ _ _ _ _ Sys AtCode)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ml.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as Aln.
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yaf _ _(proj1 block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ _(proj1 Ms)eq_refl AtCode)). }
assert(Act:Ya6 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd3c result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
assert(WsKeep:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer AtCode))as W.
exact(eq_trans W(eq_trans(proj1 Cache)(eq_sym(proj1 Cached)))). }
assert(CacheLookup:YbY lookup bs ws item).
{ refine(YA4 result lookup bs bs ws item Cached(N.le_refl _)Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys AtCode)as(owner&Owner&Buf).
pose proof Act as(h&o&f&_&_&_&_&_&Bslot&_).
rewrite Bslot in Owner;injection Owner as<-.
destruct(Yd6a lookup codefin bs pl rows n bo arr tx log builder cv Ml Act Buf Lo End Code)as(Final&KeepOlder).
destruct(evaluate_invariants _ _ _ _ Code)as(Domain&_&Endian&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (Yh guestFn_get_code,lookup) (proj1 Ml)returning_get_code_keeps_cache_pointer _ _ Code)as WsFinal.
assert(CachedFinal:YbY codefin bs ws item).
{ refine(YA4 lookup codefin bs bs ws item CacheLookup(N.le_refl _)Domain Endian WsFinal _).
intros a A Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia|exact Bound]. }
exists ready,last,tx,log,builder;split;[exact Ready|split;[exact Ext|split;[exact Exit|split;[exact Time|]]]].
split.
- change(Ya6(Yj ready)bs pl rows n bo arr tx log builder);rewrite CodeFrame;exact Final.
- split;[exact(YgzR codefin ready bs ws item CodeFrame CachedFinal)|].
split.
+intros lo hi Forest.
apply(YgzS codefin ready ws bs lo hi CodeFrame).
refine(YcoP lookup codefin ws bs lo hi _ WsFinal _).
2:{ intros a Low Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia|exact Bound]. }
refine(YcoP result lookup ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;apply Keep;lia. }
exact(YgzS done_ result ws bs lo hi Frame(proj2(Preserve lo hi Forest))).
+refine(Yd7m start sys done_ ready bs OlderLookup _).
refine(Yd7m start done_ result ready bs(Yd7n start done_ result bs Frame)_).
assert(OlderPrefix:YZH start result lookup bs).
{ apply(Yd7o start result lookup bs Dom Byte).
intros a _ Bound;apply Keep;lia. }
refine(Yd7m start result lookup ready bs OlderPrefix _).
exact(Yd7m start lookup codefin ready bs(Yd7o start lookup codefin bs Domain Endian KeepOlder) (Yd7n start codefin ready bs CodeFrame)).
Qed.
End QboF.
Module QboG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QboF QboD QSn Qic QQx QBu Qd7 QkI QbB Qgi QQF QbR Qcr Qo3 QbO Qaz Qbw Qai Qag Qav QQ QG QJ QN QT Qac QY Qah Qat Qab Qbk Qak QaXB QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example constructor_keeps_cache_pointer:keeps_key(strlit "ws")YmX Yml=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgzX input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n bs+80<=w2n(YE bs) ->Ya1 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists caller entry returned val,reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 caller/\ YbY caller bs ws item/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ evaluate(Ybk,entry)=(Some(panSem.Return val),returned) /\ YbY entry bs ws item/\ (forall lo hi,YHj sys ws bs lo hi ->YHj caller ws bs lo hi/\YHj entry ws bs lo hi) /\ YZH start sys caller bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(YgzW input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)as(ready&last&tx&log&builder&Ready&Ext&Exit&Time&Active&Cached&Preserve&OlderCode).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6U YIB Yml Yh5 ready last ret returning_system_constructor_path Ext)as(wrapper&end_&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as At.
pose proof(path_mapped _ _ _ _ Ms At)as Mw.
destruct Active as(hp&old&fresh&Ptr&_&Max&BsFit&TxFit&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Max Ready Route)as(msg&_&_&_&Keep).
assert(Dom:memaddrs wrapper=memaddrs ready)by(now rewrite(proj2 Mw),(proj2 Mr)).
pose proof(reached_byte_order _ _ _ _ From)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(CacheWrap:YbY wrapper bs ws item).
{ refine(YA4 ready wrapper bs bs ws item Cached(N.le_refl _)Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
pose proof At as Caller.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in At,Wrap.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&Visit&Call&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mw)output_wrapper_decl Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
exists wrapper,entry,returned,val;split;[exact Caller|split;[exact CacheWrap|split;[exact Visit|split;[exact Call|]]]].
split;[exact(YgzR wrapper entry bs ws item eq_refl CacheWrap)|].
split.
- intros lo hi Forest.
assert(Carry:YHj wrapper ws bs lo hi).
{ refine(YcoP ready wrapper ws bs lo hi(Preserve lo hi Forest)WsKeep _).
intros a Low Bound;apply Keep;lia. }
exact(conj Carry(YgzS wrapper entry ws bs lo hi eq_refl Carry)).
- refine(Yd7m start sys ready wrapper bs OlderCode _).
apply(Yd7o start ready wrapper bs Dom Byte).
intros a _ Bound;apply Keep;lia.
Qed.
End QboG.
Module QboH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QboG QacL QboD Q7e QYM Q1X QHj QG2 Qdy Qd7 QbB QaH Qaz QQF QbR Qcr Qo3 Qcx QbO Qby Qai Qag Qav QG QaU QJ Qaf QN QT QY Qae Qat Qab Qan QU Qez Qgk Qbd QfF Qof QaD QDF Qm6 Qba QZ QaXB QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Definition YgzY:=outside_names(strlit "process_unchecked_system_transaction"::YDi).
Local Example wrapper_unique_checked:List.forallb(YaD YPe YgzY)(functions guestAst)=true/\ List.forallb(YaD(fun q=>negb(separated YPe YgzY q)) (outside_names YDi))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YPe YgzY q)) (outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YgzZ {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 s ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 t ->s=t.
Proof.
destruct wrapper_unique_checked as(Closed&Inv&Body).
exact(Ydfs YgzY YPe Yh5 sys s t Closed Inv Body eq_refl).
Qed.
Lemma Ygza {F}(s t:state 64 F)hp stop limit ws item:table_heap_frame s t hp stop ->w2n limit<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YbY s limit ws item ->YbY t limit ws item.
Proof.
intros Fr Fit Name Cache.
refine(YA4 s t limit limit ws item Cache(N.le_refl _) (table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)Name _).
intros addr _ Room;exact(table_older_words _ _ _ _ Fr addr ltac:(lia)).
Qed.
Local Example wrapper_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ybk=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygzb input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n bs+80<=w2n(YE bs) ->Ya1 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists en after last frame msg te tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ reached Ycq en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\ Ya after(strlit "msg")msg) /\ opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\ YhR after msg te/\ Ya6 after bs pl rows n bo arr tx log builder/\ YbY after bs ws item/\ (Yaj bs tx/\ w2n YG<=w2n bs) /\ (exists fence first,Ydg after bs pl rows n bo arr tx log builder msg fence first/\ YgJ after msg bs/\ YdH after frame msg) /\ (forall lo hi,YHj sys ws bs lo hi ->YHj after ws bs lo hi) /\ YZH start sys after bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ C _ _ Sys)as Cs.
assert(Floor:w2n YG<=w2n bs).
{ pose proof Cache as(_&_&_&Above&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as End.
pose proof(proj1 Workspace);lia. }
destruct(Yd7D input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys Prior Saved Cut Run Base Bs Init Floor Lo)as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&Visit&Body&Name&Empty&Order&Active& (fence&first&Warm) &Inputs&_&_&_&wrapper&entry&hp&stop&Wrapper&EntryFrame&Entry&In&_&ActEntry&Prefix).
destruct(YgzX input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)as(caller&wrap&fin' &val&Caller&Cached&_&_&_&Preserve&OlderWrap).
assert(Same:caller=wrapper)by(exact(YgzZ sys caller wrapper Cs Caller Wrapper));subst caller.
pose proof(YgzR wrapper entry bs ws item EntryFrame Cached)as CacheEntry.
assert(Fit:w2n bs<=w2n hp).
{ destruct ActEntry as(h&old&fresh&Ptr&_&_&Before&After&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Prefix)in Ptr;injection Ptr as<-;lia. }
pose proof(YN _ _ Cs _ _ Entry)as Ce.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ Ce wrapper_keeps_cache_pointer In))as WsKeep.
pose proof(Ygza entry en hp stop bs ws item Prefix Fit WsKeep CacheEntry)as CacheEn.
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd7G input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D U P(reached_trans _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))as(after&last&At&Ret&Names&Layout&Packet&Link&EmptyAfter&G&h&Fr&Handle).
assert(Fit':w2n bs<=w2n h).
{ destruct Active as(h0&old&fresh&Ptr&_&_&Before&After&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as<-;lia. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(YN _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.
pose proof(Ygza en after h h bs ws item Fr Fit' WsAfter CacheEn)as CacheAfter.
exists en,after,last,frame,msg,te,tx,log,builder;split;[exact Visit|split;[exact At|split;[exact Ret|]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split;[exact G|split;[exact CacheAfter|split;[exact Order|]]].
split.
- exists fence,first;split.
+exact(YEs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr).
+split;[|exact(Handle fence first Warm)].
exact(Y4C en after msg bs h h Inputs Fr(YRW en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split.
+intros lo hi Forest.
refine(YcoP en after ws bs lo hi _ WsAfter _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)). }
refine(YcoP entry en ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
exact(YgzS wrapper entry ws bs lo hi EntryFrame(proj1(Preserve lo hi Forest))).
+refine(Yd7m start sys wrapper after bs OlderWrap _).
refine(Yd7m start wrapper entry after bs(Yd7n start wrapper entry bs EntryFrame)_).
assert(OlderEntry:YZH start entry en bs).
{ apply(Yd7o start entry en bs(table_memory_domain _ _ _ _ Prefix)(table_byte_order _ _ _ _ Prefix)).
intros a _ Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
refine(Yd7m start entry en after bs OlderEntry _).
apply(Yd7o start en after bs(table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)).
intros a _ Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)).
Qed.
End QboH.
Module QboI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qhe Qd5 QLd Qbo8 Qb8 QaXC QDF QZ QT Qm6 QU QdK Qan QaoR QaH Qba Qgk Qof Qai QbO QJ QbR Qab QaS QboD QboH QboE QfF QY QN QG Qez QkP QGZ Qcr.
Open Scope N_scope.
Lemma Ygzc {F}(start s t:state 64 F)ws bs item:Ya1 start ws ->YbY s bs ws item ->Ycm s ws bs ->YZH start s t bs ->Ycm t ws bs.
Proof.
intros(Sponge&_&_&nib&K&Floor)Cache Placed(_&_&Keep).
apply(placed_cache_frame s t bs ws bs item Cache Placed).
intros a L U;apply Keep;split;[lia|split;[exact U|exists nib;split;[exact K|lia]]].
Qed.
Theorem Ygzd input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaM beacon/\ reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj beacon/\ (first=sys \/Y09 Yk2 beacon Yof first sys) /\ Ydt5 lo hi/\Ya1 start ws/\ forall selected,reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yj selected=Yj beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists en after last frame msg te tx log builder pl rows n bo arr item fence head,reached(Yh guestFn_process_unchecked_system_transaction)selected Ycq en/\ reached Ycq en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\ Ydg after bs pl rows n bo arr tx log builder msg fence head/\ YgJ after msg bs/\YdH after frame msg/\ Yaj bs tx/\w2n YG<=w2n bs/\ YbY after bs ws item/\YsU after ws bs lo hi/\ Ycm after ws bs.
Proof.
intros D start Site Cut Prior Saved.
destruct(YgzV input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&bs&pl&rows&n&bo&arr&ws&item&Beacon&First&Frame&Choice&Base&Bs&Tables&KeyOrder&Workspace&Cache&Older&lo&hi&SourceLow&Forest&Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yj selected=Yj first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YHZ selected bs pl rows n bo arr)by(change(YHZ(Yj selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(YgzR first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(YgzS first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(Ygzb input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)as(en&after&last&frame&msg&te&tx&log&builder&Entry&At&Ret& (Child&Message) &Open&Packet&Link&Empty&Group&Cached& (Order&Floor) & (fence&head&Active&Inputs&Warm) &Preserve&OlderOpen).
destruct Group as(hp&old&new&Ptr&_&Limit&BsBefore&TxBefore&BsKeep&_).
assert(Alloc:YaJ(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:YsU after ws bs lo hi)by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest) (proj2(proj2(proj2 Forest))))))).
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Site Cut Prior Saved)as(b&h&w&block&output&q&Other&_&_&_&Name&_&_&W&_&_&Placed&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YeT start b beacon C Other Beacon)as ->.
assert(G:globals first=globals beacon)by exact(f_equal(@globals _ _)Frame).
rewrite<-G,Bs in Name;injection Name as<-.
pose proof(proj1 W)as PtrW;rewrite<-G,(proj1 Cache)in PtrW;injection PtrW as<-.
assert(AtFirst:Ycm first ws bs).
{ change(Ycm(Yj first)ws bs);rewrite Frame;exact Placed. }
pose proof(Ygzc start first after ws bs item Workspace Cache AtFirst(Yd7m start first selected after bs(Yd7n start first selected bs SelectedFrame)OlderOpen))as PlacedAfter.
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End QboI.
Module QboJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVY QiB Qib Qij QcA QaM QaH QaB QfF QQF Qcr Qaa Qbk Qai QG QJ Qaf QN QT Qzg Qbb Qck QSS QaXB QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem Ygze input ctxt s0 k lower s u bs ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(Ylo "frame_start")Ycj u prepared s ->w2n bs<=scratchStart ->YbY s bs ws item ->YbY u bs ws item/\ (forall lo hi,YHj s ws bs lo hi ->YHj u ws bs lo hi) /\ YZH start s u bs.
Proof.
intros D start Prior Saved Site Time Path Fence Cache.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(YbeQ start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8c input ctxt s0 k lower en D Prior Saved At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMm en s(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfS _ _ _ _ _ Path)as(last&Run&Data).
destruct(YXY s last rec(YN _ _ C _ _ Site)Key Run)as(G&Keep).
pose proof(f_equal fst Data:memory last=memory u)as Mem.
pose proof(f_equal snd Data:globals last=globals u)as Globals.
pose proof(YJm _ _ _ _ _ Path _ _(reached_root prepared s))as Visit.
assert(Ws:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(now rewrite<-Globals,G).
assert(Words:forall a,w2n a+8<=w2n bs ->memory u a=memory s a).
{ intros a Bound;rewrite<-Mem;apply Keep.
intro Eq;subst a;rewrite Yq in Bound by lia;lia. }
split.
- exact(YA4 s u bs bs ws item Cache(N.le_refl _) (YbH _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)Ws(fun a _=>Words a)).
- split.
+intros lo hi Forest;exact(YcoP s u ws bs lo hi Forest Ws(fun a _=>Words a)).
+exact(Yd7o start s u bs(YbH _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)(fun a _=>Words a)).
Qed.
End QboJ.
Module QboK.
Import Qas.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGZ Qacx Qaca QacU QacT QacX Qm6 Qacr Qig QaD Qdw Qacp QbE Qat QbO QaT QMR Qa9 Qau Qba Qch Qap Qbr QaL QZ Qai QQ QG QaU QJ QN QT Qac QY Qah Qaw Qae Qab Qan Qaa Q2D Qb3 Qbe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:YaV s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->Yl s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_)Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(Ybv _ _ _ _ _ Rows Member)as(pre&item&post&Where& ((_&Word) &_)).
change(Yl s msg 152=panSem.Word(Yo item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready&Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart(n2w 88)(w2n bs+80-88)(Yo item)88 Prefix(or_introl(conj eq_refl eq_refl)))as Sep.
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
Theorem Ygzf input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=panSem.Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) ->forall a,YO1 start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit At))as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h&old&fresh&warm&H&_&Max&BsFit&TxFit&Fence&Message&Header&_).
assert(Lo:112<=w2n bs)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
assert(Room:forall a,YO1 start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,YO1 start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,YO1 start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,YO1 start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)Prior Saved Root Ev Cells Fr Link Site(Room a A) (AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia))Ret Tm). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg Group Run)as[(_&Site&Ret)|(arm&key&stop&copied&last&Where&Rest&Frame&Key& (Al&Gap&Copy) &Gc&Next&Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=Yai base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc(or_introl Prefix)Lo Field)).
set(observe:=fun(b:word 64)len=>b=n2w 88/\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart).
{ intros b len(-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(Yd7Q copied last child tab key bs tx msg fence first owns observe Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Ranges Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Y input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&_&_&CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(Yj arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:YD(n2w 88)(w2n bs+80-88)a).
{ unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a(conj eq_refl eq_refl)Cell).
destruct Copy as(Before&_&Keep).
unfold Yn in Before,H;rewrite H in Before;injection Before as<-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
End QboK.
Module QboL.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGZ QboK Q77 Q2i Q7f QOm QDF QMR QoG Qig Ql4 Qln Qm6 QaD QZ QaL Qch Qap Qba QbE Qau Qa9 Qai Qag QQ QG QJ Qaf QN QT Qac QY Qah Qat Qab Qan QU Qq9 QFM Qcu Qaa QcH.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem Ygzg input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->forall a,YO1 start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned.
destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8D input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word&Earlier).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yl;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Ygzf input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(Yj ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End QboL.
Module QboM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qcr QFz QyW QaH Qaj Qdg Qig Qgk Qof Qm6 QDF QaD Qby QfF Qab Qbk QQ QJ QN QT QY Qac Qae Qap QZ Qbr QaL Ql4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ygzh {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item:mapped s ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->YbY s bs ws item ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YD1 false s s t(ValWord child) \/exists raised dispatch ended finish rv,reached YaA s YaN dispatch/\ evaluate(YaN,dispatch)=(YdZ raised rv,ended) /\ (YD1 raised s finish t(ValWord child) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\ Yj finish=Yj ended/\ YbY dispatch bs ws item/\ Ydg dispatch bs pl rows n bo arr tx log builder msg fence first/\ YgJ dispatch msg bs/\YdH dispatch child msg/\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\ Yan dispatch child 112 msg/\ exists depth,reached YaA s preparation s/\ reached preparation s Ya4 depth/\Yx depth=Yx s/\ reached Ya4 depth YaN dispatch/\ Yx dispatch=Yx s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Run.
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yl depth child 112=panSem.Word msg)by(unfold Yl;now rewrite Mem).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Record);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
assert(Ready:YbY dispatch bs ws item)by(exact(Ydt1 s dispatch bs ws item D Byte Data G Cache)).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Data. }
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact(YEs s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)|]].
split;[unfold YgJ,Yl in*;now rewrite Data|split].
- unfold YdH,Yl in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yx;now rewrite Data,G.
Qed.
End QboM.
Module QboN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QboL QGZ QboM QboD QQF QbR Qcr Qo3 QFz Q0L QBU QaH Qig Qln Qgk Qof Qm6 QDF QaD Qag Qav Qba Qai QfF Qab Qbk QQ QG QJ QN QT QY Qah Qaw Qaa Qap QZ Qbr Qac Qch Qan.
Open Scope N_scope.
Import QaXB QboD.
Local Opaque evaluate.
Local Transparent Yi.
Local Example preparation_dispatch_keeps_ws:keeps_key(strlit "ws")YmX YaN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygzi input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log builder msg te fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->Ya1 start ws ->YbY s bs ws item ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) -> (evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\ exists finish,YD1 true s finish t(ValWord child)) \/exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YbY post bs ws item/\ (forall lo hi,YHj s ws bs lo hi ->YHj post ws bs lo hi) /\ YZH start s post bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Workspace Cache Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->YbY finish bs ws item -> (forall lo hi,YHj s ws bs lo hi ->YHj finish ws bs lo hi) ->YZH start s finish bs ->Yd6t false s finish t(ValWord child) ->exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\YbY post bs ws item/\ (forall lo hi,YHj s ws bs lo hi ->YHj post ws bs lo hi) /\ YZH start s post bs).
{ intros finish Domain Byte Own Preserve Older(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|split]].
- apply(Ydt1 finish post bs ws item);[| |exact(f_equal fst Eq)|exact(f_equal snd Eq)|exact Own].
+rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
+rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
- split.
+intros lo hi Forest.
apply(YcoP finish post ws bs lo hi(Preserve lo hi Forest)).
*rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
*intros a Low High;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity.
+refine(Yd7m start s finish post bs Older _).
apply(Yd7o start finish post bs).
*rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
*rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
*intros a _ _;exact(f_equal(fun x=>fst x a)Eq). }
destruct(Ygzh s t child msg te bs pl rows n bo arr tx log builder fence first ws item Ms Layout Link Empty Input Warm Group Cache Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &Data&Cached&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl Cache(fun _ _ F=>F) (Yd7n start s s bs eq_refl)Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Record); [lia|reflexivity|lia|reflexivity]. }
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:YgY dispatch(child+n2w 168)%w).
{ apply(YvO start s depth dispatch lower child _ M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ygzg input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Site Prior Saved Time Cells Record Slot Handle Args Active Order Floor Ord Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YaN,dispatch) (proj1 Md)preparation_dispatch_keeps_ws _ _ Eval)as Name.
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory ended a=memory dispatch a).
{ intros a A Bound;apply Keep.
destruct Workspace as(Sponge&_&_& (nib&Startup&Room)).
split;[lia|split;[exact Bound|exists nib;split;[exact Startup|lia]]]. }
pose proof(YA4 dispatch ended bs bs ws item Cached(N.le_refl _)Dom Byte Name Words)as End.
apply(Ready finish).
+exact(eq_trans(f_equal(@memaddrs _ _)Data) (eq_trans Dom(eq_trans(proj2 Md)(eq_sym(proj2 Ms))))).
+exact(eq_trans(f_equal(@be _ _)Data)(eq_trans Byte(reached_byte_order _ _ _ _ Path))).
+exact(YgzR ended finish bs ws item Data End).
+intros lo hi Forest.
apply(YgzS ended finish ws bs lo hi Data).
refine(YcoP dispatch ended ws bs lo hi _ Name Words).
apply(YcoP s dispatch ws bs lo hi Forest).
*rewrite(f_equal snd DispatchData:globals dispatch=globals s);reflexivity.
*intros a Low High;rewrite(f_equal fst DispatchData:memory dispatch=memory s);reflexivity.
+assert(PrefixFrame:YZH start s dispatch bs).
{ split;[rewrite(proj2 Md),(proj2 Ms);reflexivity|split;[exact(reached_byte_order _ _ _ _ Path)|]].
intros a _;exact(f_equal(fun x=>fst x a)DispatchData). }
refine(Yd7m start s dispatch finish bs PrefixFrame _).
refine(Yd7m start dispatch ended finish bs _(Yd7n start ended finish bs Data)).
exact(conj Dom(conj Byte Keep)).
+exact Exit.
Qed.
End QboN.
Module QboO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhe QboI Qd5 Qb8 QT Qag QdK Qa6 QaoR QFz QaM QaH Qai QboJ QboN QaXB Qaf QJ QaU QbR Qab Qck QfF QY QN QG QvW QGZ Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Example child_tail_keeps_bs:keeps_key(strlit "bs")YdE YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygzj input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaM beacon/\ reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj beacon/\ (first=sys \/Y09 Yk2 beacon Yof first sys) /\ Ydt5 lo hi/\Ya1 start ws/\ forall selected,reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yj selected=Yj beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists after last child,reached(Yh guestFn_process_unchecked_system_transaction)selected YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) /\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\ exists finish,YD1 true after finish last(ValWord child)) \/exists launch launched item,reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ hi<=w2n ws/\w2n bs<=scratchStart/\lower<=clock launch/\ FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\ YbY launch bs ws item/\YHj launch ws bs lo hi/\ Ycm launch ws bs).
Proof.
intros D start Site Cut Prior Saved.
destruct(Ygzd input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&ws&bs&lo&hi&Beacon&First&Frame&Choice&SourceLow&Workspaces&Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)as(en&after&last&child&msg&te&tx&log&builder&pl&rows&n&bo&arr&item&fence&head&Entry&At&Ret&Child&Msg&Layout&Packet&Link&Empty&Group&Inputs&Warm&Order&Floor&Cache&Forest&Placed).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaP _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(Ygzi input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)as[Fail|(post&Prepared&Finishes&Cached&Protect&OlderPrep)].
- now left.
- right.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)as(launch&launched&Path&Launch&_&RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp&Heap&Fit&Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(Ygze input ctxt s0 k lower post launch bs ws item D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache&Keeps&OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
exact(Ygzc start after launch ws bs item Workspaces Cache Placed(Yd7m start after post launch bs OlderPrep OlderLaunch)).
Qed.
End QboO.
Module QboP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfP Qd8 Qaa Qap Qgk QaD Qa4 QaG QbP QbQ Qh6 QX2 Qg4 QQF Qcr QQ QG Qck QaM QY Qai QaH QN QT Qac QJ Qab Qah QaXB QboD QGZ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example exception_keeps_ws:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)[strlit "ws"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygzk {F}(s t:state 64 F)child rec ret bs ws item:mapped s ->empty_word s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YkC s child ->w2n bs<=scratchStart ->YbY s bs ws item ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YbY t bs ws item/\ (forall lo hi,YHj s ws bs lo hi ->YHj t ws bs lo hi) /\ (forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros Map Empty Active Cur Frame Floor Gap Quiet Bound Cache Run.
destruct(Yd8y s t child rec ret[strlit "ws"]exception_keeps_ws Map Empty Active Cur Frame Gap Quiet Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Words:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Older;apply Keep.
pose proof Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq.
assert(i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Older by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Older by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- exact(YA4 s t bs bs ws item Cache(N.le_refl _)Domain Byte(Keys _(or_introl eq_refl)) (fun a _=>Words a)).
- split;[|exact Words].
intros lo hi Forest;exact(YcoP s t ws bs lo hi Forest(Keys _(or_introl eq_refl))(fun a _=>Words a)).
Qed.
Theorem Ygzl input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->YkC s child ->w2n bs<=scratchStart ->YbY s bs ws item ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Ycj s(Yh guestFn_frame_start)en/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Ycj s driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ Ydg head bs pl rows n bo arr tx log builder msg fence first/\ YbY head bs ws item/\ (forall lo hi,YHj s ws bs lo hi ->YHj head ws bs lo hi) /\ YZH start s head bs.
Proof.
intros D start Prior Saved Site Time Active Tables Quiet Bound Cache Run.
destruct(Yd91 input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first D Prior Saved Site Time Active Tables Run)as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(Y0a input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YkC en child)by(change(YkC(Yj en)child);now rewrite Start).
destruct(Ygzk en mid child rec rv bs ws item(path_mapped _ _ _ _ Map At)Empty Ev Rec Frame Floor Gap Q Bound(YgzR s en bs ws item Start Cache)Body)as(Cached&Preserve&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact(Live Quiet)|]]]]]].
split;[exact(YgzR mid head bs ws item Head Cached)|].
split.
- intros lo hi Forest.
apply(YgzS mid head ws bs lo hi Head),Preserve.
exact(YgzS s en ws bs lo hi Start Forest).
- destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
refine(Yd7m start s en head bs(Yd7n start s en bs Start)_).
exact(Yd7m start en mid head bs(Yd7o start en mid bs Domain Byte(fun a _=>Words a)) (Yd7n start mid head bs Head)).
Qed.
End QboP.
Module QboQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q1X QG2 QYM Qdk Qav Qck QboP Qbd QaXB QG QJ Qaf QY Qai QaD Qcr QaH Qab QN QT Qd8 QaG QGZ.
Open Scope N_scope.
Local Definition Ygzm f:=outside_driver f||bool_decide(f=strlit "run_frames").
Local Example system_launch_site_is_unique:forallb(YaD Yb6W Ygzm)(functions guestAst)=true/\ forallb(YaD(fun q=>negb(separated Yb6W Ygzm q)) (outside_names YDi))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated Yb6W Ygzm q)) (outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygzn {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycj s ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycj t ->s=t.
Proof.
destruct system_launch_site_is_unique as(A&B&C).
exact(Ydfs Ygzm Yb6W Ycj sys s t A B C eq_refl).
Qed.
Theorem Ygzo input ctxt s0 k sys original launch launched lower child bs pl rows n bo arr tx log builder msg fence first ws item lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycj original ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycj launch ->lower<=clock original ->evaluate(Ycj,original)=(Some(panSem.Return(ValWord child)),launched) ->YbY original bs ws item ->YHj original ws bs lo hi ->YF launch child ->Ydg launch bs pl rows n bo arr tx log builder msg fence first ->YkC launch child ->w2n bs<=scratchStart ->exists head last out,reached Ycj launch driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ Yj launched=Yj last/\ Ydg head bs pl rows n bo arr tx log builder msg fence first/\ YbY head bs ws item/\YHj head ws bs lo hi/\ YZH start launch head bs.
Proof.
intros D start Prior Saved Sys Original At Time Run Cache Forest Active Tables Quiet Bound.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ _ _ D). }
pose proof(Ygzn sys original launch(YN _ _ C _ _ Sys)Original At)as Same.
subst original.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Visit.
destruct(Ygzl input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first ws item D Prior Saved Visit Time Active Tables Quiet Bound Cache Run)as(en&mid&rv&head&last&out&_&_&Reach&Driver&Frame&Group&Cached&Protect&Older).
exists head,last,out;exact(conj Reach(conj Driver(conj Frame(conj Group(conj Cached(conj(Protect lo hi Forest)Older)))))).
Qed.
End QboQ.
Module QboR.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import QfF QJ QbG QN QT QiB QYM Qav Qbs QaH.
Lemma YrU {F}(s:state 64 F):reached YaA s preparation s.
Proof.
change(reached(Seq Skip(Seq preparation prepared))s preparation s).
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
Example preparation_excludes_prepared:excludes_site YbNZ Y5X preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygzp {F}(en post:state 64 F):code en=Yi ->reached YaA en prepared post ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Step&Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &Skip)].
{ destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(q&u&Bad&_)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(q&u&Edge&Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)];[|now exists u].
pose proof(YaR YbNZ Y5X(proj1 prepared_unique_tables)preparation en prepared post C preparation_excludes_prepared Fin)as Bad;discriminate Bad.
Qed.
End QboR.
Module QboS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qhe QboO QboI Qb8 QaXC QT Qb3 QaG QaoR QboQ QaH Qai Qd8 Q6W Qaf QboR QJ QaU QbR Qab QaS Qdw Qck QfF QY QN QG QkP Q1X QYM Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ygzq input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after prepared post ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Ycj launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->YkC launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws lo hi item,Ydt5 lo hi/\Ya1 start ws/\ lower<=clock head/\w2n bs<=scratchStart/\ YbY head bs ws item/\YsU head ws bs lo hi/\ Ycm head ws bs.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ygzj input ctxt s0 k first lower D Sys Early Prior Saved)as(beacon&entry&ws&block&lo&hi&Visit&Site&InitFrame&Choice&Base&Workspace&FromEntry).
pose proof(YeT start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other&tailfin&frame&Other&Tail&Cases).
assert(other=after).
{ apply(YQe first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(YrU other)).
- exact(reached_trans _ _ _ _ _ _ At(YrU after)). }
subst other.
destruct Cases as[(Raised&finish&Exit)|(original&launched&item&Orig&Returns&End&Limit&Before&Bs&Cache&Forest&Placed)].
{ destruct(Ygzp after post(YN _ _ Cfirst _ _ At)Prepared)as(mid&Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(Ygzn first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp&old&fresh&warm&Ptr&Align&Fit&BsBefore&TxBefore&Fence&Msg&Arr&Slot&_).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:Ydg launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YC8 launch bs tx msg fence tab _(YS bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(Ygzo input ctxt s0 k first launch launch launched_child lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt Before RunLaunch Cache Forest Child Active Quiet Limit)as(driver_entry&final&value&DriverAt&Exec&Same&Tables&Cached&Protected&Older).
assert(driver_entry=head).
{ apply(YYb first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h&ls&fs&ws' &Heap&_&Max&Block&Tx&Gap&Message&Table&Key&_).
assert(Alloc:YaJ(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
pose proof(Ygzc start launch head ws bs item Workspace Cache Placed Older)as AtHead.
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))AtHead)))))).
Qed.
End QboS.
Module QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbc QqA QaR QN Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import panLang.
Import finite_map alist.
Import extra.
Import asm.
Import Base.
Import panSem.
Import panProps.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Permutation.
  Lemma YHp {F}(t:state 64 F)bs tx msg fence first(owns X Y:word 64->N->Prop):Y7 t bs tx msg fence first(fun p k=>owns p k \/X p k) ->Y7 t bs tx msg fence first Y ->Y7 t bs tx msg fence first(fun p k=>owns p k \/(X p k \/Y p k)).
Proof.
intros(hq&old2&fresh2&warm2&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl2&Tr2&Wa2&G2&ND&Bounds) (hp&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Fit).
assert(Eo:old2=old).
{ apply(Yif t hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yif t hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yif t hq hp msg _ _ _ Wa2 WaT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
exists hq,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R&Ap);split;[exact R|].
intros b len c k[O|[S|Z]]J.
+exact(Ap b len c k(or_introl O)J).
+exact(Ap b len c k(or_intror S)J).
+exact(proj2(proj1 GT r I)b len c k Z J).
- intros b len[O|[S|Z]];[exact(Bounds b len(or_introl O))|exact(Bounds b len(or_intror S))|].
unfold Yn in H,P;rewrite H in P;injection P as<-;exact(Fit b len Z).
Qed.
Lemma YeA {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):Y7 s bs tx msg fence first X -> (forall p k,owns p k ->X p k) ->Y7 s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Sub.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(Sub b k O)P)].
Qed.
End QeK.
Module QboT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbV Qzj QbOf QT Qb7s QU Qb3q QQ Qek QN Qau Qat QauU Qae Qa9 QayY Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Ygzr {F}(s t:state 64 F)hp ws item owns key value ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->YbY s hp ws item ->Yau owns item -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ycg 32(YeMj ws owns)key ->Ya s(strlit "t")(Yo item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop arrays,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws(Yd7 item arrays) /\Yau owns(Yd7 item arrays) /\ (Yd7 item arrays=item \/w2n hp<=w2n(array_keys arrays)) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low C Away Bounds Query T K V Run.
destruct(YeMk s t hp ws item owns key value ret M H A Limit Low C Away Bounds Query T K V Run)as(stop&arrays&Ptr&Align&Span&Final&Sep&Keep).
exists stop,arrays;refine(conj Ptr(conj Align(conj Span(conj Final(conj Sep(conj _ Keep)))))).
destruct C as(_&_&Width&Older&Ready).
destruct Final as(_&_&_&_&New).
refine(YeA6 s t hp stop item(Yd7 item arrays)(YeMj ws owns)key value ret Ready New eq_refl _ _ _ _ H A Limit M T K V Run).
- intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Ydw s hp item _ _ Ready Seg));lia.
- intros b len[(-> & ->)|Own];[|exact(Bounds b len Own)].
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
unfold sourceBase in Low;lia.
- rewrite Width;exact(proj2 Query).
- rewrite Width;exact(proj1 Query).
Qed.
Lemma Ygzs {F}(s t:state 64 F)hp top pl bs msg(X:word 64->N->Prop)item q:Yn s hp ->Yn t top ->w2n msg+176<=w2n hp ->YaB t top q ->Yo q=Yo item -> (q=item \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YlC pl bs msg item ->(forall b len,YdL msg item b len ->X b len) ->YlC pl bs msg q/\forall b len,YdL msg q b len ->Ygb s t X b len.
Proof.
intros H P M Ready Addr Shift Loc Old.
split.
- intros b len J;destruct(Yenc t hp top item q b len Ready Addr Shift J)as[Was|New];[exact(Loc b len Was)|right;lia].
- intros b len(J&L);destruct(Yenc t hp top item q b len Ready Addr Shift J)as[Was|New].
+left;exact(Old b len(conj Was L)).
+right;destruct Ready as(Base&_&Wide&Live).
destruct(Yh1 t top _ _ _ _ Live Base Wide b len J)as(A&B&C).
split;[exact A|split;[exact B|split;intros h Ph;unfold Yn in*;[rewrite H in Ph|rewrite P in Ph];now injection Ph as<-]].
Qed.
End QboT.
Module QboU.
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
Import ZArith.
Import Classical.
Import alignment.
Import QaB QboT Qr8 QT QU Qjy FirstDirectRows QQ Qek QKu QbFa Qaj Qann QN Qat Qae Qa9 Qar QayU QayY Qad Qcr QbTu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Ygzt {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbD hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ycg 32(YeMj ws owns)root ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->exists top next,Yn t top/\w2n hp<=w2n top<=w2n Yy/\YbY t top ws next/\ Yo next=Yo item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdMH _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yo item))e)in*.
destruct(YdrM _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;exists hp,item.
assert(G:globals u1=globals e)by exact(f_equal snd(eq_trans Du Mn1)).
split;[unfold Yn;cbn;rewrite G;exact(proj1 P)|split;[lia|split;[|auto]]].
apply(cache_transfer e _ hp ws item);[unfold Yx in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Cache].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(YdrM _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(YdG n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaH e2 hp fp sp)by(unfold YaH in*;rewrite Ge2;exact P).
assert(Cache2:YbY e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeMV e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfYx e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yn in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaG _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(YdG n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yo item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbY e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yn e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(Ygzr e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&ApZ&Origin&KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
exists stop3,(Yd7 item arrays).
assert(G:globals last2=globals z3)by exact(f_equal snd Dr).
split;[unfold Yn;cbn;rewrite G;exact P3'|split;[lia|split]].
+apply(cache_transfer z3 _ stop3 ws(Yd7 item arrays));[unfold Yx in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|exact CacheZ].
+split;[reflexivity|destruct Origin as[E0|L];[now left|right;change(w2n hp<=w2n(array_keys arrays));lia]].
Qed.
End QboU.
Module QboV.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbV QcH QbU1 QbOg Qhe QbU6 Qzj QboT QboU QbNX QbOf QbU5 QbTw QbU0 QbTf QbTz QbTv QaXC QT Qb7s QU Qaw Qan Qah Qb3q QnM QcB QQ Qac Qai Qcc Qek QbTt QaXA Q6S QJ QbR Qab Qann QY QN Qau Qat QG QarI Qaya Qb48 QbIZ Qae Qa9 Qar QayY Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygzu {F}(e t:state 64 F)root hp fp sp ws item(owns:word 64->N->Prop)v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbD hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->88<=w2n root ->w2n root+32<=w2n ws ->evaluate(Ywa,e)=(Some(panSem.Return v),t) ->exists top next,Yn t top/\w2n hp<=w2n top<=w2n Yy/\YbY t top ws next/\ Yo next=Yo item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun(b:word 64)len=>owns b len \/ (b=n2w 88/\len=w2n ws+40-88)).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yau X item).
{ intros b len c k[I|(-> & ->)]Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(Ydw e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(Ydw e hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
  assert(Query:Ycg 32(YeMj ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold YD;rewrite(YoW root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
exact(Ygzt e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run).
Qed.
Theorem Ygzv input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yo next=Yo item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgFS s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yep2 input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yyt s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(Yyt z t h ws item Done Cz)(conj eq_refl(or_introl eq_refl)))].
- assert(Ae:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yaa _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgH0 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct Ae as(h0&f&p&Ar&Ord).
assert(h0=h)by(unfold Yn in He;unfold YaH in Ar;rewrite He in Ar;destruct Ar as[P0 _];now injection P0);subst h0.
pose proof(YgGt s hp ws nib lo hi Ms(proj1 A) (proj1(proj2 O))Layout Forest(proj1 Work)Nib Room)as Leaf.
destruct(YgGy s e hp fp sp lo hi ws empty code_hash Ms A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(rootKey&R&L&U0).
assert(Low:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
destruct(Ygzu e y rootKey h f p ws item(fun _ _=>False)out(path_mapped _ _ _ _ Ms Into)R(Yyt z e h ws item Entry Cz)Ar Ord(proj1(proj2 Ord))Low ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)L U0 Call)as(top&next&Hy&Grow&Cy&Addr&Shift).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(YgH6 input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yyt y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|refine(conj(Yyt last t fin ws next Exit Cf)(conj Addr _))].
destruct Shift as[Eq|Above];[now left|right;lia].
Qed.
Theorem Ygzw input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->YgH8 s ws ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yo next=Yo item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YjX input ctxt s0 k sys Ycy s D Sys At)as Eq.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycy s YuV e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6d e ws lo hi).
{ apply(YcoO s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Ygzv input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yyt s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|exact(conj(Yyt z t top ws next Frame Ready)Away)].
Qed.
Theorem Ygzx input ctxt s0 k sys s t lower hp ws item ret pl bs msg(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Ycm s ws bs ->YlC pl bs msg item -> (forall b len,YdL msg item b len ->X b len) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycm t ws bs/\ exists top next,Yn t top/\YbY t top ws next/\ YlC pl bs msg next/\cache_carry hp item next/\ forall b len,YdL msg next b len ->Ygb s t X b len.
Proof.
intros D start main Sys At U P Work H Ready Bs Limit PW BM Fit Placed Loc Old Run Time.
pose proof Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
assert(Block:QaXC.YsU s ws bs beg last).
{ refine(Yfyk s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(YgHH input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
split.
- exact(proj1(YgHA input ctxt s0 k sys s t lower hp ws item(fun _ _=>False)ret pl bs msg D Sys At U P Work H Ready Limit PW BM Fit Placed Loc Reader ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)Run Time)).
- destruct(Ygzw input ctxt s0 k sys s t lower hp ws item ret D Sys At U P Work H Ready Reader Run Time)as(top&next&Ptr&New&Addr&Shift).
pose proof New as(_&_&_&_&Live).
destruct(Ygzs s t hp top pl bs msg X item next H Ptr Fit Live Addr Shift Loc Old)as(L&Keep).
exists top,next;refine(conj Ptr(conj New(conj L(conj _ Keep)))).
intros Y Away Bounds b len c w J Seg.
destruct(Yenc t hp top item next c w Live Addr Shift Seg)as[Was|After].
+exact(Away b len c w J Was).
+left;pose proof(Bounds b len J);lia.
Qed.
End QboV.
Module QboW.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdO QsF Qbm Qb5 QeH QeX QZ QtM QqU QcF QB5 Qlq QasG Qau Qat QvS QAW Qb7o Qb82 Qb7m Qb7n Qae QbE QcC.
Open Scope N_scope.
Import panLang.
  Definition Ygzy {F}(en:state 64 F)hp(bs:word 64)buf dir packet X r ix item:Prop:=exists origin registry R ks ns ord half parts records zones,let kept:=Y6G en hp dir registry R ks ns ord half parts records zones in Yd6 X origin en hp registry R packet/\YlM registry R records zones/\ YcW en hp dir parts records zones/\sourceBase<=w2n dir/\ accounts_at en hp dir(YtK registry R X)(YAc registry)ks ns ord half/\ (forall b len,YV ix b len ->YcP parts records zones b len) /\ Yau kept r/\Yau kept item/\ forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b/\YU b len buf 64.
Definition Ygzz {F}(en:state 64 F)hp(bs:word 64)buf dir packet X r item:Prop:=forall ix,FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->YaB en hp ix ->Ygzy en hp bs buf dir packet X r ix item.
Definition Yh00 {F}(en:state 64 F)(bs:word 64)dir packet X item hp parts records zones:=YlV X en dir packet hp parts records zones/\ forall p k,YV item p k ->w2n p+k<=w2n bs \/ (X p k/\YcP parts records zones p k).
Theorem Yh01 {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X r item:Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yh00 en bs dir packet X item) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->Yn en hp ->Ypu en hp bo bo bs r ->Ygzz en hp bs buf dir packet X r item.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& ((origin&registry&R&Group&Accounts&Private) &st&Named&SizeSt&ProtectedSt) &Safe) &IX) (_&Xbuf&Prefix&Index&_)Bound End BsLow Ptr(_& (_&Field) &_&_&_&Re&_)x Nx Rx.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(st=x)by(apply(Yba en hp hp st x(YaQ en hp st(proj1 ProtectedSt))(YaQ en hp x Rx));rewrite Nx in Named;now injection Named);subst st.
destruct Accounts as(_&Addr&AC);destruct(YGp en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv en bs _ _ YaL B Member)as(xs&row&ys&Eq&Slot&W&Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:YxE dir records zones(w2n bs)).
{ destruct Floor as(D&Rec&Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:YcP parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
pose proof(proj2 Slot)as V;change(Yl en bs 72=Word(Yo row))in V.
assert(row=r)by(apply(Yba en hp hp row r(YaQ en hp row RR)Re);congruence);subst r.
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj(proj2 ProtectedSt)_)))))).
assert(Low:forall b len,Y6G en hp dir registry R ks ns ord half parts records zones b len ->w2n bs<=w2n b).
{ intros b len Kept;exact(Yeyv X origin en hp dir registry R ks ns ord half parts records zones packet(w2n bs)(w2n arr+128-88)Group AT Dir Lo Prefix ltac:(lia)b len Kept). }
split.
- intros b len p size Kept Piece.
exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- split.
+intros b len p size Kept Piece;destruct(Safe p size Piece)as[Early|(Xp&Prot)].
*right;specialize(Low b len Kept);lia.
*exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir Xp Prot b len Kept).
+intros b len Kept;destruct(YeyU X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L&Size&Last).
exact(conj L(conj Size(conj Last(conj(Low b len Kept)(YWw X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept))))).
Qed.
End QboW.
Module QboX.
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
Import Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT Qas Qbm QZ QeN Qb5 QaD.
Import SiteTracker.
Import Qb86 Q0l Qa9 Qb8g.
Lemma Yh02 {F}(s:state 64 F)bs tx msg os fs ws ix b len:List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->Yf0A s bs tx msg b len -> (b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=Yo ix/\len=88) \/exists q,List.In q((os++fs)++ws) /\b=Yo q/\len=88/\Yl s bs 72<>Word b.
Proof.
intros B T W Name[Block|[Transaction|[Message|(p& -> & -> &Different& [Bound|Global])]]];try tauto.
- right;right;right;right;destruct Bound as(as0&ts&ms&Ba&Ta&Wa&J).
assert(Origin:exists q,List.In q((os++fs)++ws) /\Yo p=Yo q).
{ apply in_app_or in J as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Yez2 s s bs _ _ _ B Ba(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yez2 s s tx _ _ _ T Ta(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yez2 s s msg _ _ _ W Wa(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;right;exact I|exact E]. }
destruct Origin as(q&I&E);exists q;auto.
- right;right;right;left;rewrite Name in Global;injection Global as<-;auto.
Qed.
End QboX.
Module QboY.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW.
End QboY.
Module QboZ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
End QboZ.
Module Qboa.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QEZ QAW Qayl Qaya.
End Qboa.
Module Qbob.
Import QaQ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QAW Qayl Qaya Qboa QEZ.
End Qbob.
Module Qboc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QasG QasH Qaa Qat Qau QaL QZ Qa9 Qae Qs2 QjR Qag QaYY QlN QuP QcU QT QQ QU Qad.
Open Scope N_scope.
Import QYv QKw.
Theorem Yh03 {F}(s t:state 64 F)hp bs bo out r key value ret:Ypu s hp bo out bs r ->YaT s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YLv hp r key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT t stop q/\Ypu t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&Ptr&Grow).
destruct(Y2t s t _ M(ex_intro _ hp(conj H Al))Run Logic.I)as(h&P&A).
rewrite Ptr in P;injection P as<-.
pose proof(Yao(strlit "bs")_(proj2(proj2 fresh_call_visible)) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)as Name.
assert(Slot:Yan t bs 72(Yo r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yl;rewrite<-Old;unfold Yl.
apply(Ylk s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
unfold YoY,YU;repeat split;left;lia.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YeIx s t hp r key value ret Linked H Al Limit Supported M T K V Run)as[Same|(ns&ord&high&End&_&New)].
- pose proof(YrR t hp stop r(proj1 Grow)Same)as Live.
exists stop,r;split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[left;reflexivity|split;[exact Live|]]]]]].
exact(Ye4z s t hp stop bs bo out r r Row(proj1 Live)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_introl eq_refl)).
- unfold Yn in End,Ptr;rewrite Ptr in End;injection End as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[right;exact(N.le_refl _)|split;[exact New|]]]]]].
exact(Ye4z s t hp stop bs bo out r _ Row(proj1 New)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_intror(N.le_refl _))).
Qed.
Import Qrz Qab QasX.
Theorem Yh04 {F}(s t:state 64 F)hp bs bo out r key ret:Ypu s hp bo out bs r ->YaT s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YLv hp r key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT t stop q/\Ypu t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported Key Run.
destruct(Yp7 s t bs(Yo r)ret(proj1 M) (proj1 Row) (proj1(proj2 Row))Run)as(en&fin&val&k&Entry&Exit&Name&T&K&V&SetRun).
unfold Ya in Name,Key;rewrite Key in Name;injection Name as<-.
pose proof(Ye5X s en hp bo out bs r Entry Row)as RowEn.
pose proof(YiZ s en hp r Entry Linked)as LinkEn.
change(Yn(Yj s)hp)in H;change(mapped(Yj s))in M;rewrite<-Entry in H,M.
destruct(Yh03 en fin hp bs bo out r key(n2w 1)val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)as(stop&q&Ptr&A&Grow&Address&Place&New&Retained).
exists stop,q;split;[change(Yn(Yj t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];split;[exact(YiZ fin t stop q Exit New)|exact(Ye5X fin t stop bo out bs q Exit Retained)].
Qed.
End Qboc.
Module Qbod.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import QKz Q8c QaJ Qat Qau Qa9 Qae Qaa QaL QYv Qbh.
Open Scope N_scope.
Theorem Yh05 {F}(s:state 64 F)hp src dst key:Ybl s hp src ->YiB s(Yo src)key ->Yaw dst=Yaw src ->Yau(YV src)dst ->YLv hp dst key.
Proof.
destruct src as[tab size lanes[ks ns ord half]].
intros R(i&count&keys&stride&order&leaf& (_&C) &I& (_&K) & (_&S) & (_&O) &Read& ->)Width Apart.
pose proof R as(_&_&_&_&Al&_&_&_&pos&next&live&slots&Lay&_&_&_&Nx&Live&Shape).
destruct Lay as((KR&NR&Fit) &Before&_&_&Small&_& (_&St) & (_&Ks) &_& (_&Pos) & (_&Ord)).
cbn[table_arrays_at array_keys array_order array_nodes Yo table_stride table_lanes Yaw array_half Yde]in*.
rewrite C in Pos;injection Pos as<-;rewrite K in Ks;injection Ks as Ek;subst keys;rewrite S in St;injection St as Es;subst stride;rewrite O in Ord;injection Ord as Eo;subst order.
destruct Shape as[(-> &_)|(_&root&tag&Index&_)].
{ change(w2n i<0)in I;lia. }
destruct Index as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows i I)as(q&Sel&L);rewrite Read in Sel;injection Sel as<-.
pose proof(N.le_trans _ _ _(N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))as Bound.
set(len:=(2*half+1)*(8*lanes)).
assert(Seg:YV(Build_table_instance tab size lanes(Build_table_arrays ks ns ord half))ks len)by(right;left;split;reflexivity).
assert(Roof:w2n ks+len<=w2n hp).
{ destruct R as(Base&_&Stride&Contents);exact(proj2(proj2(YcE s hp tab size _ _ Contents Base Stride ks len Seg))). }
assert(Space:w2n leaf*(8*lanes)+8*lanes<=len).
{ unfold len;rewrite<-N.mul_succ_l;apply N.mul_le_mono_r;change(w2n leaf<=2*half)in Bound;lia. }
assert(E:w2n(ks+leaf*n2w(8*lanes))%w=w2n ks+w2n leaf*(8*lanes)).
{ pose proof(w2n_lt hp).
rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq;[reflexivity|lia]. }
apply(Yecq hp dst(ks+leaf*n2w(8*lanes))%w lanes).
- apply aligned_iff;change(w2n(ks+leaf*n2w(8*lanes))%w mod 8=0);rewrite E.
apply aligned_iff in Al;change(w2n ks mod 8=0)in Al.
rewrite N.add_mod by discriminate;rewrite Al;replace(w2n leaf*(8*lanes))with((w2n leaf*lanes)*8)by ring;rewrite N.mod_mul by discriminate;reflexivity.
- rewrite Width;exact Small.
- rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Roof;nia.
- intros b n p width(-> & ->)D;specialize(Apart ks len p width Seg D).
unfold YU in*;rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Apart;nia.
Qed.
Import QayF QcF Qbm QaT QaR QZ.
Import list.
Import pan_commonProps.
Theorem Yh06 {F}(s:state 64 F)bs tx msg fence first hp owns outer key dst:Y7 s bs tx msg fence first owns ->Yn s hp ->Yl s tx 32=Word outer ->YiB s outer key ->Yan s bs 72(Yo dst) ->Ybl s hp dst ->YLv hp dst key.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H Field Key(_&Block)Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &Size&_)).
destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(r&Ar& ((_&R) &Width&_)).
change(Yl s tx 32=Word(Yo src))in Tx;rewrite Tx in Field;injection Field as<-.
change(Yl s bs 72=Word(Yo r))in R.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In r old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(Yba s hp hp r dst(proj1(proj1 Group r Read))Ready);congruence);subst r.
apply(Yh05 s hp src dst key(proj1(proj1 Group src Member))Key).
- change(Yaw src=20)in Size;change(Yaw dst=20)in Width;congruence.
- apply(proj2 Group dst src Read Member);rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj(map Yo old)(map Yo fresh)Outer(Yo src));[rewrite<-E;now apply in_map|now apply in_map].
Qed.
Import string.
Import mlstring.
Import Ast.
Import QT QZ QaL.
End Qbod.
Module Qboe.
Import list.
Import pan_commonProps.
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
Import Qau QaL Qae Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaR QaT QaL Qbm QaJ QcF QZ QbO QeN QaD.
Import SiteTracker.
Import Qb86 Q0l Qa9 Qbh Qb3 Qas Qaa QayF.
Theorem Yh07 {F}(s:state 64 F)bs pl rows count bo arr tx log buf msg fence first packet stop hp r:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y7 s bs tx msg fence first owns ->Yn s hp ->88<=w2n bs ->w2n buf+64<=w2n tx ->Yan s bs 72(Yo r) ->Ybl s hp r ->exists outer,Yl s tx 32=Word(Yo outer) /\Yaw outer=20/\Ybl s hp outer/\ (forall b len,YV outer b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,YV outer b len ->YU b len buf 64) /\Yau(YV outer)r.
Proof.
intros owns(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H Low Buf(_&Block)Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &Size&_)).
destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(dst&Ar& ((_&Dst) &Width&_)).
change(Yl s tx 32=Word(Yo src))in Tx;change(Yl s bs 72=Word(Yo dst))in Dst.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In dst old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In dst((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(Yba s hp hp r dst Ready(proj1(proj1 Group dst Read)));congruence);subst dst.
assert(Ne:Yo r<>Yo src).
{ rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj(map Yo old)(map Yo fresh)Outer(Yo src));[rewrite<-E;now apply in_map|now apply in_map]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold YbE;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(proj1 Group src Member)as(Rs&Apart).
exists src;refine(conj Tx(conj Size(conj Rs(conj _(conj _(proj2 Group r src Read Member Ne)))))).
- destruct Rs as(Base&Width0&Wide&Live);intros b len C.
pose proof(YcE s hp _ _ _ _ Live Base Wide b len C)as B.
pose proof(Apart(n2w 88)_ b len Prefix C)as Order;unfold YU in Order;change(w2n(n2w 88:word 64))with 88 in Order;lia.
- intros b len C;pose proof(Apart buf 64 b len Buffer C);unfold YU in*;lia.
Qed.
End Qboe.
Module Qbof.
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
Import QDG Qat Qa9 Qau QaL Qaa Qa0 Qdq QaT Qbm QZ QJ Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QoC Qek Q86.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q7B QavR QOQ QeN QaJ QKz QTG Qaua QauY Qaa Qab QaT QaL.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Import Qe6 Qbh Qa9 Qaa QZ.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:Ybl s hp r ->YiB s(Yo r)key ->memaddrs t=memaddrs s -> (forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YiB t(Yo r)key.
Proof.
intros Ready(i&count&keys&stride&ord&leaf&C&Lt&K&S&O&Read&E)Dom Keep.
assert(Header:YV r(Yo r)88)by(left;auto).
destruct Ready as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide _ _ Header)as(_&_&HeadEnd).
assert(Field:forall off val,off+8<=88 ->Yan s(Yo r)off val ->Yan t(Yo r)off val).
{ intros off val B(D&V);split;[rewrite Dom;exact D|unfold Yl in*;rewrite(Keep _ _ _ Header);[exact V|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(arr:=table_arrays_at r)in*;set(cap:=Yde arr).
destruct Live as(_&_&_&_&End&pos&next&live&slots& (_&_&_&Pos&_&_&_&_&_&Count&Order) &_).
destruct Count as(_&Count);destruct Order as(_&Order).
pose proof(proj2 C)as C0;pose proof(proj2 O)as O0;rewrite C0 in Count;injection Count as<-;rewrite O0 in Order;injection Order as Eq.
exists i,count,keys,stride,ord,leaf;split;[exact(Field 24 _ ltac:(lia)C)|split;[exact Lt|split;[exact(Field 32 _ ltac:(lia)K)|split;[exact(Field 8 _ ltac:(lia)S)|split;[exact(Field 48 _ ltac:(lia)O)|split;[|exact E]]]]]].
assert(Seg:YV r ord((cap+1)*8))by(right;right;right;split;[exact Eq|reflexivity]).
rewrite(Keep _ _ _ Seg);[exact Read|].
unfold YD,Yf8;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq;unfold cap,arr in*;rewrite<-Eq in End;pose proof(w2n_lt hp);lia.
Qed.
End Qbof.
Module Qbog.
Import list.
Import pan_commonProps.
Import QeR.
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
Import Qau Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaR QaT QaJ QcF QZ QeN.
Import SiteTracker.
Import Qb86 QMF Q0l Qa9 Qas Qaa QayF QlC Qpl.
Definition YPh {F}(s t:state 64 F)tx:=Yl t tx 32=Yl s tx 32/\ forall hp src,Ybl s hp src ->Yl s tx 32=Word(Yo src) ->Ycf(YV src)s t.
Lemma Yh08 {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->Yj7 s bs tx msg owns X ->Ycf X s t ->YPh s t tx.
Proof.
intros(h&os&fs&ws&P&Al&Lim&Block&Tx&Msg&Bound&End&Bs&Ts&Bl&Tr&Wa&G&_)Cov Keep.
specialize(Cov h os fs ws P Bl Tr Wa G).
assert(KeptWord:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cov a C)as(b&n&O&W);exact(Keep b n a O W). }
split.
- unfold Yl;apply KeptWord;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- intros hp src Rd Slot.
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(q&At& ((_&S) &_)).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
change(Yl s tx 32=Word(Yo q))in S.
assert(src=q)by(apply(Yba s hp h src q Rd(proj1(proj1 G q Member)));congruence);subst q.
intros b len a Part W;apply KeptWord;right;right;right;exists src,b,len;auto.
Qed.
Lemma Yh09 {F}(s t:state 64 F)tx hp src:YPh s t tx ->memaddrs t=memaddrs s ->be t=be s ->Ybl s hp src ->Yl s tx 32=Word(Yo src) ->Ybl t hp src.
Proof.
intros(_&Keep)Dom Byte Ready Slot;pose proof(Keep hp src Ready Slot)as W.
destruct Ready as(Base&Width&Wide&Contents);refine(conj Base(conj Width(conj Wide _))).
exact(Ymt s t hp hp(Yo src)(Yaw src)(table_stride src)(table_lanes src)(table_arrays_at src)Contents(N.le_refl _)Width eq_refl Dom Byte W).
Qed.
Lemma Yh0A {F}(s t u:state 64 F)tx:YPh s t tx ->memaddrs t=memaddrs s ->be t=be s ->YPh t u tx ->YPh s u tx.
Proof.
intros First Dom Byte(Slot&Later);split;[exact(eq_trans Slot(proj1 First))|].
intros hp src Ready Field b len a Seg W.
exact(eq_trans(Later hp src(Yh09 s t tx hp src First Dom Byte Ready Field)(eq_trans(proj1 First)Field)b len a Seg W)(proj2 First hp src Ready Field b len a Seg W)).
Qed.
End Qbog.
Module Qboh.
Import QWs.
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
Import Qau Qae Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qbi QaT QbE QbV Qbm QaJ QcF QZ QbO QeN QaD.
Import QfO SiteTracker.
Import Qb86 Q0l Qa9 QasG Qb8g Qbh Qb3 Qas Qaa QboX Qnr.
Theorem Yh0B {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yn s hp ->Ypu s hp bo bo bs r ->forall b len,Yf0A s bs tx msg b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\YU b len buf 64/\ forall p size,YV r p size ->YU b len p size.
Proof.
intros owns(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions&Other)Low Order Buf Tx Hp Row.
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct Row as(_&Slot&_&_&_&R&_);pose proof(proj2 Slot)as Field.
destruct(YBr s bs tx msg fence first hp owns Runtime Hp)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
pose proof Runtime as(ht&os0&fs0&ws0&Ptr&A&Max&BL&TL&MF&Fst&Bound&_).
assert(ht=hp)by(unfold Yn in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst ht.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold YbE;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
assert(Find:forall rr,List.Forall2(YaU s bs)(block_rows++[YaL])rr ->(forall q,List.In q rr ->Ybl s hp q) ->List.In r rr).
{ intros rr Bind Get;destruct(Ybv s bs _ _ YaL Bind Member)as(xs&q&ys&Eq& (_&FieldQ) &_).
assert(J:List.In q rr)by(rewrite Eq;apply in_elt);change(Yl s bs 72=Word(Yo q))in FieldQ.
assert(q=r)by(apply(Yba s hp hp q r(Get q J)R);congruence);now subst q. }
assert(InOld:List.In r(old++fresh))by(apply in_or_app;left;apply(Find old B);intros q J;apply(proj1(proj1 G q(in_or_app _ _ _(or_introl J))))).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;apply(Find os Bl);intros q J;apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J))))))).
pose proof(proj2(proj1 Gr r InR))as Apart.
intros b len C;destruct(Yh02 s bs tx msg os fs ws ix b len Bl Tr Wa Name C)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&J& -> & -> &Diff)]]]].
- split;[lia|split;[unfold YU;lia|intros p k S;exact(Apart bs 80 p k ltac:(left;left;left;left;auto)S)]].
- split;[lia|split;[unfold YU;lia|intros p k S;exact(Apart tx 72 p k ltac:(left;left;right;auto)S)]].
- split;[lia|split;[unfold YU;lia|]];intros p k S.
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
specialize(Apart fence _ p k Own S);unfold YU in*;lia.
- assert(Head:YV ix(Yo ix)88)by(left;auto).
pose proof(Ydw s hp ix _ _ Ready Head)as Bounds;split;[lia|split].
+pose proof(Scratch buf 64 _ _(conj eq_refl eq_refl)Head);unfold YU in*;lia.
+intros p k S;assert(K:YPu bs tx(old++fresh)p k)by(right;right;exists r;auto).
pose proof(IXapart p k _ _ K Head);unfold YU in*;lia.
- assert(Head:YV q(Yo q)88)by(left;auto).
destruct(proj1 Gr q J)as((Base&W&Wide&Live) &SepQ).
pose proof(YcE s hp _ _ _ _ Live Base Wide _ _ Head)as Bounds.
pose proof(SepQ(n2w 88)_ _ _ Prefix Head)as After;unfold YU in After;change(w2n(n2w 88:word 64))with 88 in After.
split;[lia|split].
+pose proof(SepQ buf 64 _ _ Buffer Head);unfold YU in*;lia.
+intros p k S;exact(proj2 Gr r q InR J ltac:(congruence)_ _ p k Head S).
Qed.
End Qboh.
Module Qboi.
Import list.
Import pan_commonProps.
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
Import Qau Qae Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT QaJ QcF QZ QeN QaD.
Import QfO SiteTracker.
Import Qb86 Q0l Qa9 QasG Qb8g Qb3 Qas Qaa Qboe Qbog Qboh QlC.
Definition Y8Z {F}(s:state 64 F)bs tx msg b len:=Yf0A s bs tx msg b len \/exists h src,Ybl s h src/\Yl s tx 32=Word(Yo src) /\YV src b len.
Lemma Yh0C {F}(s t:state 64 F)bs tx msg(fence:word 64):w2n tx+72<=w2n fence ->Ycf(Y8Z s bs tx msg)s t ->YPh s t tx.
Proof.
intros R Keep;split.
- unfold Yl;apply(Keep tx 72);[left;right;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- intros hp src Ready Slot b len a Seg W;apply(Keep b len a);[right;exists hp,src;auto|exact W].
Qed.
Theorem Yh0D {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yn s hp ->Ypu s hp bo bo bs r ->forall b len,Y8Z s bs tx msg b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\YU b len buf 64/\ forall p size,YV r p size ->YU b len p size.
Proof.
intros owns Tables Low Order Buf Tx H Row b len[Old|(h&q&Rd&Slot&Seg)].
- exact(Yh0B s bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r Tables Low Order Buf Tx H Row b len Old).
- pose proof Row as(_&SlotR&_&_&_&Ready&_).
destruct(Yh07 s bs pl rows count bo arr tx log buf msg fence first packet stop hp r(proj1 Tables)H Low Tx SlotR Ready)as(src&Field&_&R&Bounds&Away&Both).
assert(q=src)by(apply(Yba s h hp q src Rd R);congruence);subst q.
exact(conj(Bounds b len Seg)(conj(Away b len Seg)(fun p size C=>Both b len p size Seg C))).
Qed.
End Qboi.
Module Qboj.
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
Import QDG Qat Qa9 Qa0 Qdq QbE QaT Qbm QZ QG QJ Qaf Qab QU QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QoC Qek Q86.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q7B QavR QOQ QeN Qawr QaJ QKz QTG Qaua QauY Qab QaT QU.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Theorem Yh0E {F}(initial x en:state 64 F)bs pl rows n bo arr tx log builder msg fence first:code initial=Yi ->reached QG.entry_call initial YbX x ->reached YbX x index_body en -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log builder msg fence first ->exists addr tab,Ya en(strlit "addr")addr/\Yl en tx 16=Word tab/\YiB en tab addr.
Proof.
intros C Start At Capture G.
destruct(YeBG YbX initial x en eq_refl eq_refl C Start At)as(caller&addr&Call&In&Arg&Entry).
destruct(YeBU YbX initial x caller addr iteration_index_scope C Start Call In)as(b&item&finish&aw&i&value&Iter&Aw&T&I&Item&Origin&Exit).
pose proof(YeBa x b(YN _ _ C _ _ Start)Iter)as ->.
assert(Frame:Yj en=Yj x)by congruence.
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
destruct(Ybv x tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yl x tx 16=Word(Yo r))in Field.
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Ready.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yj item)=memaddrs(Yj x));now rewrite Origin).
destruct(YeGO x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yj item)a=memory(Yj x)a);now rewrite Origin))as(cnt&Count&RowsAt).
assert(E:aw=Yo r)by(pose proof(Capture aw Aw);congruence);subst aw.
destruct(Yblb _ _ _ _ _ _ T I Count Item)as[Bad|(Less&Body)];[discriminate Bad|].
destruct(RowsAt i Less)as(keys&stride&ord&leaf&Keys&Str&Order&Read&_).
destruct(YblY _ _ _ _ _ _ _ _ _ T I Keys Str Order Read Body)as(v&Id);injection Id as Addr _.
exists addr,(Yo r);split;[exact Arg|split;[change(Yl(Yj en)tx 16=Word(Yo r));rewrite Frame;exact Field|]].
change(YiB(Yj en)(Yo r)addr);rewrite<-Origin in Frame;rewrite Frame;change(YiB item(Yo r)addr).
exists i,cnt,keys,stride,ord,leaf;repeat first[split;[assumption|]|assumption].
Qed.
End Qboj.
Module Qbok.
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
Import QDG Qat Qa9 Qau Qaa QbO Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ QY Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QoC Qek Q86.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q7B QavR QOQ QeN QaJ QKz QTG Qaua QauY Qaa Qab QaT QU.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Import Qbof Qboj Qb3k QaR QaJ QaD QZ Qev QauZ Qaa Qb3 QHT Qbb.
Theorem Yh0F {F}(initial x en u:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in mapped initial ->reached QG.entry_call initial YbX x ->reached YbX x index_body en ->reached index_body en(Yq7 false)u -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Y7 en bs tx msg fence first owns ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n buf+64<=w2n tx ->exists addr tab,Ya u(strlit "addr")addr/\Yl u tx 16=Word tab/\YiB u tab addr.
Proof.
intros base owns M Root At Miss Capture R Group KB Hi.
destruct(Yh0E initial x en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)Root At Capture R)as(addr&tab&Arg&Slot&Key).
destruct(YeBQ initial en u buf addr(proj1 M)(reached_trans _ _ _ _ _ _ Root At)Miss KB Arg ltac:(pose proof(w2n_lt tx);lia))as(Au&Write).
assert(Own:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(YenA en u bs tx msg fence first owns buf 64 Group Own ltac:(lia)Hi Write)as(Field&_).
destruct Group as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&Rows&_&G&_).
set(spec:=Build_record_table 16 20 24 32).
destruct(Ybv en tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&E) &Width&_).
change(Yl en tx 16=Word(Yo q))in E;rewrite E in Slot;injection Slot as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 G q InQ)as(Ready&Apart).
exists addr,(Yo q);split;[exact Au|split;[exact(eq_trans Field E)|]].
apply(indexed_row_key_segment_frame en u h q addr Ready Key(YbH _ _ _ _ Miss)).
intros b len a Seg Cell;apply Write;destruct(Apart buf 64 b len Own Seg);unfold YD in Cell;[right|left];lia.
Qed.
End Qbok.
Module Qbol.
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
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb9 Qc1 Qan Qah Qai QbLV QHT.
Import alignment.
Import Qht Qb6r Qb80 QbLW QbLX Qaw.
Theorem Yh0G input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YbA t msg.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfph input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(Yfpj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YmU s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YmU m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
split.
- exact(Frame z t Exit(Yeyt start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
- exact(YmU z t msg Exit(Yfpi start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
Qed.
End Qbol.
Module Qbom.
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
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb9 Qc1 Qan Qah Qai QbLV QHT.
Import alignment.
Import QbLX Qaw QzC Qb81 QbLY.
Theorem Yh0H input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ymf s t tx(Yew owns lo bs arr buf).
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfph input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
destruct(Yfpk input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as(Rd&Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
destruct(Yeyu start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)Alloc)as(Ad&Aw).
set(wanted:=Yew owns lo bs arr buf).
assert(ReadObs:Ymf g m tx wanted).
{ split;[exact Rd|intros w(Lo&_&_&_&b&n0&O&Cell);exact(Rw b n0 w O Cell Lo)]. }
assert(AllocObs:Ymf a z tx wanted).
{ split;[exact Ad|intros w(_&Lw&R&Buf&_);apply Aw;[exact Lw|destruct R;auto]]. }
exact(YtY s g t tx wanted(YDd s g tx wanted En) (YtY g m t tx wanted ReadObs(YtY m a t tx wanted(YDd m a tx wanted After) (YtY a z t tx wanted AllocObs(YDd z t tx wanted Exit))))).
Qed.
End Qbom.
Module Qbon.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ QJ Q3o Qef Qasc Qasd QHT QaM.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition Yh0I p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->P(Yj s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yj t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YvZ p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t).
Hypothesis Miss:Yh0I(Yq7 true).
End BuilderIndex.
End Qbon.
Module Qboo.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ Qfv QJ Qaf Qef QzS QHT.
Theorem Yh0J {F}root(start s t:state 64 F)addr key buf rv:code start=Yi ->reached root start(Yq7 true)s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")key ->Ya s(strlit "kb")buf ->evaluate(Yq7 true,s)=(Some(panSem.Return rv),t) ->exists getter mid pre last val,reached root start(YVm true)getter/\ Yj getter=Yj s/\Ya getter(strlit "addr")addr/\Ya getter(strlit "key")key/\ evaluate(YVm true,getter)=(Some(panSem.Return val),mid) /\ reached root start(YhT true)pre/\Yj pre=Yj mid/\ Ya pre(strlit "kb")buf/\Ya pre(strlit "addr")addr/\Ya pre(strlit "key")key/\evaluate(YhT true,pre)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\clock t=clock last/\clock last<=clock mid.
Proof.
intros C At Addr Key Buf Run;unfold Yq7 in At,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(YN _ _ C _ _ At)in Look.
cbn[Ye5a]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr,Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YVm true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
eexists;exists mid;eexists;exists last,val;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|]]]]]]].
repeat split;try assumption;try(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption).
Qed.
End Qboo.
Module Qbop.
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
Import QN QT QU Qa1 QaB Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcL Qf0 Qab QaQ QQ Qbg Qfv QJ Qaf Q3o Qev Qef Qasc Qasd QHT Qvg QaM.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition Yh0K p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->P(Yj s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(Yj t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YvZ p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t).
Hypothesis Hit:forall s,P s ->Q s.
Hypothesis Miss:Yh0K(Yq7 true).
Lemma Yh0L p q:YvZ p ->falls_through p=true ->Yh0K q ->Yh0K(Seq p q).
Proof.
intros Piece Fall Next s t rv At K A S Live Run;destruct(YaG _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|unfold Ya;rewrite L;exact A|unfold Ya;rewrite L;exact S|exact G|exact Tail].
Qed.
Lemma Yh0M retshape args g e:Yh0K(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq7 true))).
Proof.
intros s t rv At K A S Live Run;destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YN _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ysl _ mid val(YN _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by(exact Frame);rewrite Exit.
destruct(Ye5d _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- rewrite H,Fr;exact(Hit _ Live).
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A|unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem Yh0N {F}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop):mapped start -> (forall p s t,YvZ p ->reached(builder_index_body true)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t)) -> (forall s,P s ->Q s) ->Yh0K start buf addr slot P Q(Yq7 true) ->forall t rv,FLOOKUP(globals start)Ybm=Some(ValWord buf) ->Ya start(strlit "addr")addr ->Ya start(strlit "key")slot ->P(Yj start) ->evaluate(builder_index_body true,start)=(Some(panSem.Return rv),t) ->Q(Yj t).
Proof.
intros M Key Hit Miss t rv B A S Live Run.
assert(At:reached(builder_index_body true)start(builder_index_body true)start)by(apply reached_root).
cbn[builder_index_body]in At,Run.
all:destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)Ybm=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(Q(Yj last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with Yh0K _ _ _ _ _ _ _=>assert(Prefix:Yh0K start buf addr slot P Q q); [|exact(Prefix en last rv Visit(YaS _ _ _) (Yat start(strlit "kb") (ValWord buf) (strlit "addr")addr ltac:(discriminate)A) (Yat start(strlit "kb") (ValWord buf) (strlit "key")slot ltac:(discriminate)S)Live Tail)]end end.
all:repeat first[solve[eapply Yh0M;[exact M|exact Hit|exact Miss]]|eapply Yh0L;[exact Key|unfold YvZ;auto 6|reflexivity|]].
Qed.
End Qbop.
Module Qboq.
Import Base.
Import words.
Import list.
Import panSem.
Import QaR Qat QKz Qbof QayF Qaa Qau QaT QZ Qab.
Open Scope N_scope.
Definition Ynr {F}(s:state 64 F)tx addr:=exists tab,Yl s tx 32=Word tab/\YiB s tab addr.
Lemma Yh0O {F}(s t:state 64 F)tx key:Yj t=Yj s ->Ynr s tx key ->Ynr t tx key.
Proof.
intros E;change(Ynr(Yj s)tx key ->Ynr(Yj t)tx key);now rewrite E.
Qed.
Lemma Yh0P {F}(s t:state 64 F)bs tx msg fence first owns buf addr:Y7 s bs tx msg fence first owns ->owns buf 64 ->w2n buf+64<=w2n tx ->Ynr s tx addr ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Ynr t tx addr.
Proof.
intros(hp&old&fresh&warm&H&A&M&Bs&Tx&Rest)Own Before(tab&Slot&Key)Dom Keep.
destruct Rest as(_&_&_&_&_&_&Tr&_&Group&_).
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&V) &_)).
change(Yl s tx 32=Word(Yo src))in V;rewrite Slot in V;injection V as Eq;subst tab.
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
destruct(proj1 Group src Member)as(Ready&Apart).
exists(Yo src);split.
- unfold Yl in*;rewrite Keep;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- apply(indexed_row_key_segment_frame s t hp src addr Ready Key Dom).
intros b len a Seg Cell;pose proof(Apart buf 64 b len Own Seg)as Away;apply Keep;unfold YD in Cell;unfold YU in Away;lia.
Qed.
End Qboq.
Module Qbor.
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
Import QDG Qat Qa9 Qaa QbO Qa0 Qdq QaT Qbm QQ QJ Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QbLV QHT QzS Qbok Qb83 QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom Qbon Qboo Qbop Qboq.
Theorem Yh0Q {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in let Inv:=fun u=>(Tables u/\YbA u msg) /\Ymf en u tx wanted in mapped en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->Tables en ->YbA en msg ->Ynr en tx addr -> (forall s z v,reached index_body en(YVm true)s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->Inv s ->Ynr s tx addr ->evaluate(YVm true,s)=(Some(panSem.Return v),z) ->Inv z) -> (forall s z v,reached index_body en(YhT true)s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->Inv s ->evaluate(YhT true,s)=(Some(panSem.Return v),z) ->Inv z) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->Inv t.
Proof.
intros owns Tables Inv M KB Ad K Low Hi Away Init Stable Origin Get Alloc Run.
assert(Transfer:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E((T&Sep) &O);split;[split;[exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E T)|exact(YmU u v msg E Sep)]|].
exact(YtY en u v tx wanted O(YDd u v tx wanted E)). }
assert(Id:forall a:state 64 F,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(Transfer(Yj t)t(eq_sym(Id t))).
set(P:=fun u=>Inv u/\Ynr u tx addr).
assert(Pframe:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(T&O);exact(conj(Transfer u v E T)(Yh0O u v tx addr E O)). }
refine(Yh0N en buf addr slot P Inv M _ _ _ t ret KB Ad K(Pframe en _(Id en)(conj(conj(conj Init Stable)(YDd en en tx wanted eq_refl))Origin))Run).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ M Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Pframe b _(Id b));destruct(Pframe(Yj a)a(eq_sym(Id a))Ta)as(((T&S) &O) &Ix).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T Ev)as(Tb&Fd&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
split;[|exact(Yh0P a b bs tx msg fence first owns buf addr(proj1 T)Buf Hi Ix(proj1(evaluate_invariants _ _ _ _ Ev))Words)].
split;[exact(conj Tb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T S Ev))|].
apply(YtY en a b tx wanted O);split;[exact Fd|intros w X;exact(Words w(Away w X))].
- intros u(I&_);exact I.
- intros a b v Reach Key A S Ta Ev.
destruct(Yh0J index_body en a b addr slot buf v(proj1 M)Reach A S Key Ev)as(g&mid&pre&last&val&G&Fg&Ag&Kg&Rg&Site&Fp&Bp&Ap&Sp&Rp&Fb&_).
apply(Transfer b _(Id b));apply(Transfer last b Fb).
refine(Alloc pre last v Site Bp Ap Sp _ Rp);apply(Transfer mid pre Fp).
destruct(Pframe(Yj a)g(eq_trans Fg(eq_sym(Id a)))Ta)as(Tg&Ig);exact(Get g mid val G Ag Kg Tg Ig Rg).
Qed.
End Qbor.
Module Qbos.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import Qbor.
End Qbos.
Module Qbot.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QasG QcU QasW QasV QasU Q6S QgV QasX.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Import Qa9 Qboc QYv.
Theorem Yh0R input ctxt s0 k sys s t lower bs bo out hp r key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->YaT s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YLv hp r key -> (forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT t stop q/\Ypu t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Ydzs(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yn(Yj t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];split;[exact(YiZ s t hp r Frame Link)|exact(Ye5X s t hp bo out bs r Frame Row)].
- pose proof(Ye5X s en hp bo out bs r Entry Row)as RowEn.
pose proof(YiZ s en hp r Entry Link)as LinkEn.
change(Yn(Yj s)hp)in H;change(mapped(Yj s))in Ms;rewrite<-Entry in H,Ms.
destruct(Yh04 en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)as(mid&q&Ptr&Am&Span&Address&Loc&New&Kept).
pose proof(Ye5X fin before mid bo out bs q Back Kept)as Ready.
pose proof(YiZ fin before mid q Back New)as Linked.
change(Yn(Yj fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Ycy,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Ye5W input ctxt s0 k sys before last lower bs bo out mid q rv D Sys Site U P Ready Linked Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)as(stop&HP&Align&Bound&L&R).
exists stop,q;split;[change(Yn(Yj t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];split;[exact(YiZ last t stop q Exit L)|exact(Ye5X last t stop bo out bs q Exit R)].
Qed.
End Qbot.
Module Qbou.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qdc.
Import ProtectedGlobal.
Import QaX QaT QhI QbY Qab Qat QfS Qa9 QgV Qef QeQ QbX QaQ QiF Qnj Qha Qkb QiP QaYI Qbe Qf0 Qvg Qasc Qap Qa7 QgM Qwt Qlc Qow QmZ Qr7 Qg2 Q53 QtU Qa0Z QZH Qa0x QZU QFU QaBh QaEN Q0c QaEO QhA QgI QYL Qhl QdH QaP QpE Q8B Qaa1 QiZ QaYF QayR QayT Quj QPP QQh Q8G Qcs QaoR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
  Import Qaya.
  End Qbou.
Module Qbov.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QEZ QAW Qayl Qaya Qboa.
End Qbov.
Module Qbow.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdO QaD Qb5 QzS Qev Qas Qci QZ QT Qag QU QeB Qaw Qb3 Qan QbOV Qah Qht QzC QKz Qbor Qboq QhB QQ Qc1 Qac Qai Q6S Qaq QJ QaU QTp Qb6s QfO Qlq QEZ Qb6v Qcw QY QMF Qau Qat QG Qb6u QarI QAW Qaya QlC Qb9y QasV Qae Qad.
Open Scope N_scope.
Local Abbreviation YhH:=(YhT true).
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
  Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycy) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh0S input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->YFT s X ->Tables s ->YbA s msg ->Yj7 s bs tx msg owns X ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables Decl start Sys At U Pair H Al Low Limit Nib Bounds Cache Ts Stable Cover Dc Ic Wc Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yaa _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,X b n ->YD b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
split;[split|split].
- apply(YdV t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h p r z=>forall b k,YeW t h dir p r z b k ->X b k)).
exact(YexK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem Yh0T {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhH s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->Yz7 s hp buf X ->Tables s ->YbA s msg ->Yj7 s bs tx msg owns X ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->evaluate(YhH,s)=(Some(panSem.Return ret),t) -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables M Base Root H Al Limit Low Buf End Align K Bounds Away Live Ts Stable Cover Dc Ic Wc Run.
destruct(YexO initial s t hp buf ret bs tx msg fence first owns X M Base Root H Al Limit Low Buf End Align K Bounds Away Live(proj1 Ts)Cover Run)as((top&P&Al' &Span&Ix) &Runtime&Words).
pose proof(path_mapped _ _ _ _ M Root)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(storage_allocation_frame_keys)as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&At);exact(Yao _ _ Closed(YhH,s)(proj1 Ms)At _ _ Run). }
split;[split|split].
- apply(YdV t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h p r z=>forall b k,YeW t h dir p r z b k ->X b k)).
exact(YexK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem Yh0U input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->Tables s ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 32=Word outer ->YiB s outer addr -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall u hp,reached(Yh guestFn_get_pre_tx_storage)s Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low Initial Sep Arg Slot Row Owned Cache Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
refine(YfyT s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer ret wanted Ms Initial Sep Arg Slot Row Owned _ Run).
intros u v Reach Local Tu Su Tail.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Al&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Cache u hp Reach Tu H)as(nib&X&Nib&Bounds&Sites&Cover&Dc&Ic&Wc).
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Tail in Time;cbn[snd]in Time.
exact(Yh0S input ctxt s0 k sys u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X wanted D Sys(reached_trans _ _ _ _ _ _ At Reach)U Pair H Al ltac:(lia)Limit Nib Bounds Sites Tu Su Cover Dc Ic Wc Tail ltac:(lia)).
Qed.
Theorem Yh0V input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbA en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) ->Ynr en tx addr -> (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbA t msg) /\Ymf en t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(Yh0Q en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret wanted(path_mapped _ _ _ _ M Root)KB A K BsHi BufHi Away Init Sep Source _ _ Run).
- intros g z v G Arg Key((Tg&Sg) &Og) (outer&Slot&Row)Get.
pose proof(YaP _ _ _ _ G)as Time;rewrite Run,Get in Time;cbn[snd]in Time.
destruct(Yh0U input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg Slot Row Owned(fun u hp Path=>Cache u hp(reached_trans _ _ _ _ _ _ G Path))Get ltac:(lia))as(Post&O).
exact(conj Post(YtY en g z tx wanted Og O)).
- intros u z v Site Key Arg Slot((Tu&Su) &Ou)Alloc.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Pal&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Fresh u hp Site Tu H)as(X&Bounds&Aside&Live&Cover&Dc&Ic&Wc).
destruct(Yh0T start u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp v X wanted M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)H Pal Limit ltac:(lia)ltac:(unfold sourceBase in Low;lia)ltac:(lia)Al Key Bounds Aside Live Tu Su Cover Dc Ic Wc Alloc)as(Post&O).
exact(conj Post(YtY en u z tx wanted Ou O)).
Qed.
End Qbow.
Module Qbox.
Import Qbov.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QEZ QAW Qayl Qaya Qboa Qbob.
End Qbox.
Module Qboy.
Import QaQ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcF Qat QbO Qc2 Qau QfS QaT Qa9 QT QJ QZ QaQ Qbh QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QbO Qab QJ Qau.
Open Scope N_scope.
Import Qbh Qbm QbE Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal QfO Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QAW Qayl Qaya Qboa QEZ QasG.
Lemma Yh0W {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp r:registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ypu en hp bo bo bs r ->forall b len,YV r b len ->w2n bs+80<=w2n b.
Proof.
intros(_&top&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&_) (_&Slot&Low&Cap&_&Ready&_)b len Piece.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv en bs _ _ YaL B Member)as(xs&q&ys&Eq&Bind&_).
assert(InR:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 G q InR)as(Rq&Aq).
assert(E:Yo r=Yo q)by(pose proof(proj2 Slot)as S;pose proof(proj2 Bind)as V;change(Yl en bs 72=Word(Yo q))in V;congruence).
assert(r=q)by(exact(Yba en hp top r q Ready Rq E));subst q.
set(regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
pose proof(Aq _ _ b len Pref Piece)as Dis;unfold YU in Dis;change(w2n(n2w 88:word 64))with 88 in Dis.
destruct Ready as(Base&Width&Wide&Content);pose proof(YcE en hp _ _ _ _ Content Base Wide b len Piece)as Range;lia.
Qed.
End Qboy.
Module Qboz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QgV.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Import Qa9.
End Qboz.
Module Qbp0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qkv QcF Qat Qau QfS Qae QaT Qa9 QU QQ QT QJ QZ QaQ Qb5 QaR QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qaa QiN QeR QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qbm QbE Qa9 QaR Qa6 Qy0 Qag QlC QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import QMF ProtectedGlobal Qaa Qb6u.
Import panLang.
Example storage_allocation_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k YQr)(functions guestAst) &&keeps_key k YQr YhH) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QlN Qfu QWs QeR Q0l QcU QasG.
Theorem Yh0X {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhH s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->Yz7 s hp buf X ->Y7 s bs tx msg fence first region ->Yj7 s bs tx msg region X ->Ypu s hp bo out bs r ->YaT s hp r ->evaluate(YhH,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YaT t top r/\Ypu t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Link Run.
destruct(YexO initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)as((top&Pt&AlT&Span&Ix) &Runtime&Words).
destruct(YBr s bs tx msg fence first hp region Tables H)as(os&fs&ws&B&T&W&Group&_).
assert(Keep:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p&len&R&Cell);exact(Words p len a R Cell). }
destruct Row as(Bs& (D&Old) &BL&BH&Lo&R&Str&Outside&Miss&Sep).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl s bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaT t top r).
{ apply(YrR t hp top r(proj1 Span));apply(Yfc s t hp r Link Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span(conj L _)))).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BLt&Tx&Fence&After&Bound&BsT&_).
refine(conj BsT(conj(conj _ _) (conj BL(conj _(conj Lo(conj(proj1 L)(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold Yl in Old|-*;rewrite Keep;[exact Old|left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qbp0.
Module Qbp1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QgV Qasc.
Definition builder_index_body(storage:bool):=Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End Qbp1.
Module Qbp2.
Import Qbos Qbou.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QEZ QAW Qayl Qaya.
End Qbp2.
Module Qbp3.
Import Qbos Qbou.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ QEZ QAW Qayl Qbp2 Qaya.
End Qbp3.
Module Qbp4.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qci QT Qag QU QayZ Qrz Qaw Qan Qah Qex QhB QQ Qac Qai Qdf Q6S QgV Qaq QJ Qab QasG QasX Qcw Qpl Qs2 QY QaJ QN Qau Qat QG QarI Qaya QayR QasV Qae Qa9 QayY Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
  Theorem Yh0Y input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YqM u ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu u hp bo out bs r ->Yn u hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,P b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yau P r ->sourceBase<=w2n ws ->YbY u hp ws item ->Yau P item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall before cache h,reached YqM u Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ya u(strlit "addr")key ->evaluate(YqM,u)=(Some(panSem.Return rv),v) ->lower<=clock v -> (exists stop,Yn v stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy) /\ forall b n a,P b n ->YD b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(Yie YqM u v(w2n hp)rv(proj1 Mu)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Span).
pose proof(Qaw.Yaa _ _ _ D)as Base.
assert(Range:YgZ u).
{ exists hp;split;[exact H|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(YqM,u)(reached_trans _ _ _ _ _ _ Sys At)eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Pt&_&_&Align).
unfold Yn in Ptr;rewrite Ptr in Pt;injection Pt as<-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(Ydzs YqM u u v key rv(reached_root _ _)(proj1 Mu)A Run)as[Frame|(en&fin&before&last&rv' &Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(Ye5X u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs&Slot&_&_&_&Ready&_).
destruct(Yp7 en fin bs(Yo r)rv'(proj1 Men)Bs Slot Mark)as(en2&fin2&val&k2&E2&X2&_&T&K&V&SetRun).
assert(Ready2:Ybl en2 hp r).
{ destruct Ready as(L&W&Wd&C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(Ymt en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yj en2)=memaddrs(Yj en));rewrite E2;reflexivity.
- change(be(Yj en2)=be(Yj en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(Yj en2)c0=memory(Yj en)c0);rewrite E2;reflexivity. }
assert(H2:Yn en2 hp)by(change(Yn(Yj en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(Yj en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau Q r ->forall b n a,Q b n ->YD b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1&Q2&Q3).
change(memory(Yj fin)a0=memory(Yj en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(Ylk en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3(proj1(YfV Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1&Q2&Q3&_);lia. }
destruct(Yie(Yh guestFn_record_pre_state_read)en fin(w2n hp)rv' (proj1 Men)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid&Ptr&Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 Qdf.block_pointer_after_init)(Yh guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(Yn(Yj fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(Yj fin))(strlit "ws")=FLOOKUP(globals(Yj en))(strlit "ws"));rewrite X2,<-E2.
exact(Yao _ _(proj1 cache_setter_retains_ws)(Yh guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(WB:YbY before mid ws item).
{ apply(Yyt fin before mid ws item Back).
apply(YeMn en fin hp mid ws item(Yyt u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(YqM,u)))<=clock(snd(evaluate(Ycy,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(Ycy,before))))by(rewrite Read;exact End).
assert(Sites:YFT before P).
{ apply(YeMm start before P lower M(Qaw.Yaa _ _ _ D)U Pr(reached_trans _ _ _ _ _ _ Sys Site)EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' &Hc&Wc).
exists ws,(Yo item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88&B24&Bhp&Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(storage_suffix_word input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold YD in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End Qbp4.
Module Qbp5.
Import Qef.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Qbp4 Qb5 Q3o Qfi Qasc Qev QZ QT Qag QU Qaw Qan Qaa Qah Qvg QaM QQ QHT QasU Qac Qai ProtectedGlobal Q6S QJ Qab QasG QasX Qfv Qpl QY QaJ QN Qa1 Qau Qat QG QarI Qb5B Qaya QlC QayR QayT Qae Qa9 QcL Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Theorem Yh0Z {F}(s t:state 64 F)p buf hp bs bo out r:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->Ypu s hp bo out bs r ->Yn s hp -> (forall b n,YFN bs r b n ->YU b n buf 64) ->evaluate(p,s)=(None,t) ->locals t=locals s/\Yn t hp/\Ypu t hp bo out bs r.
Proof.
intros Piece M K Fit Row H Apart Run.
destruct(YKo s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall b n a,YFN bs r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Region[Low End];specialize(Apart b n Region);unfold YU in Apart;apply Around;lia. }
assert(Linked:Ybl t hp r).
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Row))))))as(L&W&Wide&C).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ymt s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n a Seg Cell;exact(Keep b n a(or_intror Seg)Cell). }
split;[exact Loc|split;[unfold Yn;now rewrite Same| ]].
destruct Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold Yl in*;rewrite(Keep bs 80 _(or_introl(conj eq_refl eq_refl)));[exact Old|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact Linked|auto]]]].
Qed.
Definition Yh0a {F} hp bs bo out r(s:state 64 F):=Yn s hp/\Ypu s hp bo out bs r.
Lemma Yh0b {F} hp bs bo out r(s t:state 64 F):Yj t=Yj s ->Yh0a hp bs bo out r s ->Yh0a hp bs bo out r t.
Proof.
intros Frame(H&R);split;[change(Yn(Yj t)hp);now rewrite Frame|exact(Ye5X s t hp bo out bs r Frame R)].
Qed.
Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YFN bs r b n ->YU b n buf 64.
Hypothesis CacheBuf:forall b n,YSz ws item b n ->YU b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yy.
Hypothesis Width:Yaw ix=60.
Hypothesis Sep:Yau(YuR owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en YqM getter ->Yh0a hp bs bo out r getter ->Ya getter(strlit "addr")addr ->FLOOKUP(globals getter)(Yag true)=Some(ValWord(Yo ix)) ->YaB getter hp ix ->YbY getter hp ws item ->evaluate(YqM,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->YesO ix h0 buf owns mid/\Ycf owns getter mid.
Definition Yh0c(s:state 64 F):=Yh0a hp bs bo out r s/\Ya s(strlit "addr")addr/\Ya s(strlit "kb")buf/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\YaB s hp ix/\YbY s hp ws item.
Definition Yh0d p:=forall(s t:state 64 F)rv,reached index_body en p s ->Yh0c s ->evaluate(p,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YesO ix h0 buf owns t/\Ycf owns s t.
Lemma Yh0e s:Yh0c s ->YesO ix h0 buf owns s.
Proof.
intros((H&_) &_&_&G&Ready&_);exists hp,ix;exact(conj H(conj Al(conj Range(conj G(conj Width(conj Ready(conj Sep(conj eq_refl(or_introl eq_refl))))))))).
Qed.
Lemma Yh0f:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.
Lemma Yh0g p s:reached index_body en p s ->mapped s.
Proof. intro At;exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)). Qed.
Lemma Yh0h p q:YvZ p ->falls_through p=true ->Yh0d q ->Yh0d(Seq p q).
Proof.
intros Piece Fall Next s t rv At(Idx&A&K&G&Ready&WC)Run Time.
pose proof(Yh0g _ _ At)as Ms.
destruct(YaG _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct Idx as(H&Row).
destruct(Yh0Z s u p buf hp bs bo out r Piece Ms K Yh0f Row H Apart Put)as(Loc&Hu&Ru).
destruct(YKo s u buf p Piece(proj1 Ms)K Yh0f Put)as(_&Around).
assert(Same:forall k,FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
assert(ReadyU:YaB u hp ix).
{ destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s u hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n cell Seg Cell;apply Around.
pose proof(Sep buf 64 b n(or_intror(conj eq_refl eq_refl))Seg)as Ap2;unfold YU,YD in*;lia. }
assert(WU:YbY u hp ws item).
{ apply(YeMn s u hp hp ws item WC(N.le_refl _)Dom Byte(Same _)).
intros b n a Cc Cell;apply Around;pose proof(CacheBuf b n Cc)as Ap2;unfold YU,YD in*;lia. }
assert(Fu:Yh0c u).
{ split;[exact(conj Hu Ru)|split;[unfold Ya;rewrite Loc;exact A|split;[unfold Ya;rewrite Loc;exact K|split;[rewrite Same;exact G|split;[exact ReadyU|exact WU]]]]]. }
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))Fu Tail Time)as(Fin&Kept).
split;[exact Fin|intros b len a O Cell;rewrite(Kept b len a O Cell);apply Around].
pose proof(Away b len O)as Ap2;unfold YU,YD in*;lia.
Qed.
Lemma Yh0i:Yh0d(Yq7 true).
Proof.
intros s t rv At(Idx&A&K&G&Ready&WC)Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct(Ye5b true index_body en s t addr buf rv(proj1 Men)At A K Run)as(getter&mid&pre&last&val&GetAt&Entry&Arg&Get&PreAt&Back&Buffer&Tail&Exit&Cl&Lower).
destruct(Getter getter mid val GetAt(Yh0b hp bs bo out r s getter Entry Idx)Arg ltac:(change(FLOOKUP(globals(Yj getter))(Yag true)=Some(ValWord(Yo ix)));rewrite Entry;exact G) (ready_frame s getter hp ix Entry Ready)(Yyt s getter hp ws item Entry WC)Get ltac:(lia))as(LiveMid&K1).
pose proof(YesQ initial index_body en h0 buf owns M Base Root Owned Away BufLow BufHigh BufAl Low ix)as LA.
destruct(LA pre last rv PreAt Buffer(YesP ix h0 buf owns mid pre Back LiveMid)Tail)as(Fin&K2).
split;[exact(YesP ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell.
rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(K2 b len a O Cell).
rewrite(f_equal(fun x=>memory x a)Back:memory pre a=memory mid a),(K1 b len a O Cell).
exact(f_equal(fun x=>memory x a)Entry).
Qed.
Lemma Yh0j retshape args g e:Yh0d(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq7 true))).
Proof.
intros s t rv At Fs Run Time.
pose proof(Yh0g _ _ At)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ysl(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye5d _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- split;[exact(YesP ix h0 buf owns s t(eq_trans Exit(eq_trans Hit Fr))(Yh0e s Fs))|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- destruct Fs as(Idx&A&K&G&Ready&WC).
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Fp:Yh0c pre).
{ split;[exact(Yh0b hp bs bo out r s pre Fr Idx)|split;[unfold Ya;rewrite Loc by discriminate;exact A|split;[unfold Ya;rewrite Loc by discriminate;exact K|split]]].
- change(FLOOKUP(globals(Yj pre))(Yag true)=Some(ValWord(Yo ix)));rewrite Fr;exact G.
- split;[exact(ready_frame s pre hp ix Fr Ready)|exact(Yyt s pre hp ws item Fr WC)]. }
destruct(Yh0i pre last rv Visit Fp Body ltac:(lia))as(Fin&Kept).
split;[exact(YesP ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.
Theorem Yh0k t rv:Yh0c(set_var(strlit "kb")(ValWord buf)en) ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->YesO ix h0 buf owns t/\Ycf owns en t.
Proof.
intros Fx Key Run Time.
pose proof(reached_root index_body en)as At.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)Ybm=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yj t=Yj last)by(rewrite Final;reflexivity).
assert(Tl:lower<=clock last).
{ assert(Cl:clock t=clock last)by(rewrite Final;reflexivity);lia. }
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:Yh0d q); [|destruct(P st last rv Visit Fx Tail Tl)as(Fin&Kept)]end.
- repeat first[solve[apply Yh0j]|apply Yh0h;[unfold YvZ;auto 6|reflexivity|]].
- split;[exact(YesP ix h0 buf owns last t Ex Fin)|].
intros b len a O Cell;rewrite(f_equal(fun s=>memory s a)Ex:memory t a=memory last a),(Kept b len a O Cell);reflexivity.
Qed.
End Cached.
Theorem Yh0l input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YqM u ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu u hp bo out bs r ->Yn u hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n h0<=w2n hp ->FLOOKUP(globals u)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB u hp ix ->Yau(YuR owns buf)ix -> (forall b n,YeMS owns buf ix b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yau(YeMS owns buf ix)r ->sourceBase<=w2n ws ->YbY u hp ws item ->Yau(YeMS owns buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall before cache h,reached YqM u Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ya u(strlit "addr")key ->evaluate(YqM,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YesO ix h0 buf owns v/\Ycf owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(Yh0Y input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)as((stop&Ptr&Ast&Span) &Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(Yao _ _(proj1 storage_index_global_closed)(YqM,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.
  Theorem Yh0m input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu en hp bo out bs r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (forall b n,YFN bs r b n ->YU b n buf 64) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0/\w2n bs<=w2n b) ->(forall b len,owns b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix ->Yau(YuR owns buf)ix ->w2n bs<=w2n(Yo ix) ->Yau owns r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeMS owns buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall b n,YSz ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->YesO ix h0 buf owns t/\Ycf owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0 Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n Yy)by lia.
eapply(Yh0k start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption; [|split;[exact(Yh0b hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg&Rg)Arg NameG ReadyG WG Get Lower.
apply(Yh0l input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(reached_trans _ _ _ _ _ _ At GetAt)U Pr Rg Hg Al Hi Floor); [exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|intros before cache h Seen;exact(Entries before cache h(reached_trans _ _ _ _ _ _ GetAt Seen))|exact Arg|exact Get|exact Lower].
+intros b n[[O|(-> & ->)]|Seg].
*specialize(Owned b n O);lia.
*lia.
*pose proof ReadyG as(L&_&Wide&C).
destruct(Yh1 getter hp _ _ _ _ C L Wide b n Seg)as(B1&B2&B3).
pose proof(ready_segments_above getter hp ix ReadyG b n Seg);lia.
+intros b n c len[[O|(-> & ->)]|Seg]SegR.
*exact(ApOwns b n c len O SegR).
*pose proof(Apart c len(or_intror SegR))as Ap2;unfold YU in*;lia.
*exact(ApIx b n c len Seg SegR).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(Yyt en _ hp ws item eq_refl WC).
Qed.
End Qbp5.
Module Qbp6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qag QU Qrz QfT Qaa QaL QQ Qab QhU QYv QasG QasX Qs2 QN Qau Qat QjR QiP QayT QaT QaYY Qae Qa9 QhM QcC QasH Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import alignment.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
  Theorem Yh0n {F}(s t:state 64 F)hp bs bo out r key value ret:Ypu s hp bo out bs r ->YaB s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YLv hp r key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&Ptr&Grow).
destruct(Y2t s t _ M(ex_intro _ hp(conj H Al))Run Logic.I)as(h&P&A).
rewrite Ptr in P;injection P as<-.
pose proof(Yao(strlit "bs")_(proj2(proj2 fresh_call_visible)) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)as Name.
assert(Slot:Yan t bs 72(Yo r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yl;rewrite<-Old;unfold Yl.
apply(Ylk s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
unfold YoY,YU;repeat split;left;lia.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Fresh as(Base&W&Wide&Min&Ak&An&Ao&End&Shape).
set(tab:=Yo r)in*;set(a:=table_arrays_at r)in*;set(size:=Yaw r)in*;set(stride:=table_stride r)in*.
destruct Shape as[(Lay&Head&Empty)|(pos&next&Ready0&Range&Twice)].
- destruct(YbXP s t tab(n2w 1)size stride(array_keys a)(array_nodes a)(array_order a)(n2w 0)(Yde a)(Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Live).
assert(R:YaB t stop r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact(N.le_trans _ _ _ End(proj1 Grow))|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply YbdM;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a/\2=2*1);lia]. }
exists stop,r;refine(conj Ptr(conj A(conj Grow(conj eq_refl(conj(or_introl eq_refl)_))))).
exact(Ye4z s t hp stop bs bo out r r Row(YaQ t stop r R)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_introl eq_refl)).
- set(P:=fun ks ns ord cap=>(ks=array_keys a/\ns=array_nodes a/\ord=array_order a/\cap=Yde a) \/ks=hp).
assert(Entry:YJk s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[left;repeat split;reflexivity|].
exact(conj Ready0(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(YbmV s t tab hp key(Word value)ret size stride(table_lanes r)P Entry ltac:(intros;right;reflexivity)H Al Limit Base W eq_refl ltac:(intros ks ns ord cap p nx Rd[(-> & -> & -> & ->)| ->];[exact Supported|];destruct Supported as(Foot&Fit&_);exact(conj Foot(conj Fit(Yblt s tab hp ns ord p size stride cap key(proj1(proj1 Rd))Foot Fit))))M T K V Run)as(top&Pt&Align&Room&ks&ns&ord&half&p&nx&Origin&Rd&Count&Twice' &Min' &Ak' &An' &Ao' &End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:YaB t top(Yd7 r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
assert(Loc:Yd7 r new=r \/w2n hp<=w2n(array_keys(table_arrays_at(Yd7 r new)))).
{ destruct Origin as[(-> & -> & -> &Cap)| ->];[left|right;reflexivity].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity. }
exists top,(Yd7 r new);refine(conj Pt(conj Align(conj Room(conj eq_refl(conj Loc _))))).
exact(Ye4z s t hp top bs bo out r _ Row(YaQ t top _ R)eq_refl eq_refl(proj1 Room)Name Slot Bo Out Loc).
Qed.
Theorem Yh0o {F}(s t:state 64 F)hp bs bo out r key ret:Ypu s hp bo out bs r ->YaB s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YLv hp r key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported Key Run.
destruct(Yp7 s t bs(Yo r)ret(proj1 M) (proj1 Row) (proj1(proj2 Row))Run)as(en&fin&val&k&Entry&Exit&Name&T&K&V&SetRun).
unfold Ya in Name,Key;rewrite Key in Name;injection Name as<-.
pose proof(Ye5X s en hp bo out bs r Entry Row)as RowEn.
pose proof(QayT.ready_frame s en hp r Entry Fresh)as LinkEn.
change(Yn(Yj s)hp)in H;change(mapped(Yj s))in M;rewrite<-Entry in H,M.
destruct(Yh0n en fin hp bs bo out r key(n2w 1)val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)as(stop&q&Ptr&A&Grow&Address&Place&Retained).
exists stop,q;split;[change(Yn(Yj t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];exact(Ye5X fin t stop bo out bs q Exit Retained).
Qed.
End Qbp6.
Module Qbp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp6 Qbm QzS Qci QZ QT Qag QU Qaw Qan Qaa Qah Qex Qa6 QhB QeR QQ QasU Qac Qai Qdf Qy0 Q6S Qaf QgV Qaq QJ Qab QcF QYv QasG QasX Qcw Qpl QY QMF QWs Qbh QaJ QaR QN Qau Qat QG Qb6u QlC QayT QasV Qae Qa9 QbE Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
Theorem Yh0p input ctxt s0 k sys en last lower bs bo out hp r rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu en hp bo out bs r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs+80<=w2n(Yo r) ->YFT en(YFN bs r) ->evaluate(Ycy,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ Ypu last next bo out bs r.
Proof.
intros D start Sys Here U P Row Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YFN bs r b n ->YD b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower(YFN bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcE en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yie Ycy en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:Ybl last next r).
{ pose proof Ready as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Ymt en last hp next _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcE en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|]]].
split;[rewrite(Yao _ _(proj1 Qdf.block_pointer_after_init) (Ycy,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yl in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YD|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|auto]]]].
Qed.
Theorem Yh0q input ctxt s0 k sys s t lower bs bo out hp r key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->YaB s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YLv hp r key -> (forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Ydzs(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yn(Yj t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];exact(Ye5X s t hp bo out bs r Frame Row).
- pose proof(Ye5X s en hp bo out bs r Entry Row)as RowEn.
pose proof(QayT.ready_frame s en hp r Entry Link)as LinkEn.
change(Yn(Yj s)hp)in H;change(mapped(Yj s))in Ms;rewrite<-Entry in H,Ms.
destruct(Yh0o en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)as(mid&q&Ptr&Am&Span&Address&Loc&Kept).
pose proof(Ye5X fin before mid bo out bs q Back Kept)as Ready.
change(Yn(Yj fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Ycy,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Yh0p input ctxt s0 k sys before last lower bs bo out mid q rv D Sys Site U P Ready Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)as(stop&HP&Align&Bound&R).
exists stop,q;split;[change(Yn(Yj t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];exact(Ye5X last t stop bo out bs q Exit R).
Qed.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import panLang.
Theorem Yh0r {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhH s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->Yz7 s hp buf X ->Y7 s bs tx msg fence first region ->Yj7 s bs tx msg region X ->Ypu s hp bo out bs r ->evaluate(YhH,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Ypu t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Run.
destruct(YexO initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)as((top&Pt&AlT&Span&Ix) &Runtime&Words).
destruct(YBr s bs tx msg fence first hp region Tables H)as(os&fs&ws&B&T&W&Group&_).
assert(Keep:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p&len&R&Cell);exact(Words p len a R Cell). }
destruct Row as(Bs& (D&Old) &BL&BH&Lo&R&Str&Outside&Miss&Sep).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl s bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:Ybl t top r).
{ destruct R as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Ymt s t hp top _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span _))).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BLt&Tx&Fence&After&Bound&BsT&_).
refine(conj BsT(conj(conj _ _) (conj BL(conj _(conj Lo(conj L(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold Yl in Old|-*;rewrite Keep;[exact Old|left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qbp7.
Module Qbp8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qbp7 Qbp5 Qbm QzS Qev Qas QZ QT QU Qaw Qb3 Qan Qaa Qah Qb83 Qht Qb84 Qb6r Qbod Qboq QQ QHT QasU Qac Qai QbO Q6S QJ QaU Qab QcF Q5t QfO QasG Qasd QY QMF QaR QN Qau Qat QG Qboo Qbop QlC Qb8d QasV Qae Qa9 QbE Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yh0s input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(builder_index_body true)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ynr s tx addr ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached(builder_index_body true)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YbA s msg ->Ya s(strlit "key")slot -> (forall g z v,reached(builder_index_body true)s(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) -> (forall pre mid,reached(builder_index_body true)s(YhT true)pre ->Tables pre ->Yn pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\Yz7 pre mid buf X/\Y7 pre bs tx msg fence first region/\Yj7 pre bs tx msg region X) ->evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu t stop bo out bs q/\(q=r \/Yf05 t q).
Proof.
intros region Tables D start Sys At U Pair Row Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Yh0a hp bs bo out r u/\Tables u/\YbA u msg/\Ynr u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yn u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypu u h bo out bs q/\(q=r \/Yf05 u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Pre:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Yh0b hp bs bo out r u v E Ir)(conj(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YmU u v msg E Su)(Yh0O u v tx addr E Xu)))). }
assert(Post:forall u v,Yj v=Yj u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&R&Choice);destruct(Yh0b h bs bo out q u v E(conj Ph R))as(Hv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Rv _))))));destruct Choice as[X|Y];[now left|right;exact(Yf06 u v q E Y)]. }
apply(Post(Yj t)t(eq_sym(Id t))).
refine(Yh0N s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H Row)(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&Ra) &Ta&Sa&Xa).
destruct(Yh0Z a b p buf hp bs bo out r Piece Ma K Fit Ra Ha Apart Ev)as(Loc&Hb&Rb).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(Yh0P a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb Rb)(conj Tb(conj(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Ru(or_introl eq_refl))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(Yh0J(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yj a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Rg) &Tg&Sg&Xg).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
assert(Lg:YaB g hp r).
{ destruct Tg as(_&h0&pts&recs&zs&os&fs&ac&P0&_&Bl&_&Gr&Strong&_).
assert(h0=hp)by(unfold Yn in P0,Hg;rewrite Hg in P0;now injection P0);subst h0.
destruct(Ybv g bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field0) &_).
assert(J:List.In q os)by(rewrite Eq;apply in_elt).
change(Yl g bs 72=Word(Yo q))in Field0.
assert(q=r)by(apply(Yba g hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl J))))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))));pose proof(proj2(proj1(proj2 Rg)));congruence).
subst q;exact(Strong r(in_or_app _ _ _(or_introl J))(or_introl J)). }
pose proof Xg as(outer&Field&Indexed).
pose proof(Yh06 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))))as Resident.
destruct(Yh0q input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))as(h&q&Hm&Am&Span&Eq&Loc&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(YrY mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Yh0b h bs bo out q mid pre Fp(conj Hm Rm))as(Hp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Yh0r start pre z h buf v bs tx msg fence first region X bo out q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Alloc)as(top&Pt&AlT&Grow&Rt).
pose proof(Yf07 start pre z h buf v bs tx msg fence first region X q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1(proj2(proj2(proj2(proj2(proj2 Rp))))))(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yj b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Rt(or_intror NewSep)))))));lia.
Qed.
End Qbp8.
Module Qbp9.
Import QbO QaD Qau QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbO Qc7.
Import alignment.
Import QasG QcU QasV QasU Q6S Qkt QgV QHT QzS Qasc Qev Qasd QaR QMF QlC Qb3 Qht Qbp0 Qasb Qbop Qboo QfO Q5t Qb6r Qb83 Qb84 Qas QaD Qboq Qbod Qbot Qb8d.
Theorem Yh0t input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(builder_index_body true)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu s hp bo out bs r ->YaT s hp r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ynr s tx addr ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached(builder_index_body true)s Ycy before ->Ypu before mid bo out bs q ->Yo q=Yo r ->YFT before(YFN bs q)) ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YbA s msg ->Ya s(strlit "key")slot -> (forall g z v,reached(builder_index_body true)s(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) -> (forall pre mid,reached(builder_index_body true)s(YhT true)pre ->Tables pre ->Yn pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\Yz7 pre mid buf X/\Y7 pre bs tx msg fence first region/\Yj7 pre bs tx msg region X) ->evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT t stop q/\Ypu t stop bo out bs q/\(q=r \/Yf05 t q).
Proof.
intros region Tables D start Sys At U Pair Row Link Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Ye5e hp bs bo out r u/\Tables u/\YbA u msg/\Ynr u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yn u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\Yo q=Yo r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaT u h q/\Ypu u h bo out bs q/\(q=r \/Yf05 u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Pre:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Ye5f hp bs bo out r u v E Ir)(conj(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YmU u v msg E Su)(Yh0O u v tx addr E Xu)))). }
assert(Post:forall u v,Yj v=Yj u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&L&R&Choice);destruct(Ye5f h bs bo out q u v E(conj Ph(conj L R)))as(Hv&Lv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Lv(conj Rv _)))))));destruct Choice as[X|Y];[now left|right;exact(Yf06 u v q E Y)]. }
apply(Post(Yj t)t(eq_sym(Id t))).
refine(Yh0N s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H(conj Link Row))(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&La&Ra) &Ta&Sa&Xa).
destruct(Ye5c a b p buf hp bs bo out r Piece Ma K Fit Ra La Ha Apart Ev)as(Loc&Hb&Lb&Rb).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(Yh0P a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb(conj Lb Rb))(conj Tb(conj(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Lu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Lu(conj Ru(or_introl eq_refl)))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(Yh0J(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yj a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Lg&Rg) &Tg&Sg&Xg).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
pose proof Xg as(outer&Field&Indexed).
pose proof(Yh06 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1 Lg))as Resident.
destruct(Yh0R input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))as(h&q&Hm&Am&Span&Eq&Loc&Lm&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(YrY mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Ye5f h bs bo out q mid pre Fp(conj Hm(conj Lm Rm)))as(Hp&Lp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Yh0X start pre z h buf v bs tx msg fence first region X bo out q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Lp Alloc)as(top&Pt&AlT&Grow&Lt&Rt).
pose proof(Yf07 start pre z h buf v bs tx msg fence first region X q M(Qaw.Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1 Lp)(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yj b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Lt(conj Rt(or_intror NewSep))))))));lia.
Qed.
End Qbp9.
Module QbpA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qld QeB QdO QFn Qab QQ Qat Qa9 Qb7s QEf Qae Qau QCf.
Open Scope N_scope.
Theorem Yh0u {F}(s t:state 64 F)hp top dir parts records zones ix next:YcW s hp dir parts records zones ->Yry s hp parts records zones ix ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->YaB t top next ->Yo next=Yo ix -> (next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->exists more,YcW t top dir more records zones/\Yry t top more records zones next.
Proof.
intros D(Ri&Protect)M Dom Byte H Grow Name Keep Rn Addr Rel.
pose proof D as(Ptr&_&_&Bounds&_&Lists).
pose proof(Yeyb s t hp top(YV ix)ix next Ptr H Rn Addr Rel(fun _ _ S=>S))as Pieces.
set(more:=if N.leb(w2n hp+24)(w2n top)then YqW parts hp top else parts).
assert(Shape:more=parts \/(more=YqW parts hp top/\w2n hp+24<=w2n top)).
{ unfold more;destruct(N.leb_spec(w2n hp+24)(w2n top));auto. }
exists more;split;[exact(YqC s t hp top dir parts more records zones D M Dom Byte H Grow Shape Name Keep)|split;[exact Rn|]].
intros b len Seg;destruct(Pieces b len Seg)as[Old|(Min&Wide&Start&End)].
- destruct(Protect b len Old)as((p&width&InP&L&U) &Away);split;[exists p,width;split;[unfold more;destruct(_<=? _);[now left|exact InP]|auto]|exact Away].
- specialize(Start hp Ptr);specialize(End top H).
assert(B:w2n hp+24<=w2n top)by lia;apply N.leb_le in B.
split;[exists hp,(w2n top-w2n hp);split;[unfold more;rewrite B;right;auto|lia]|].
split;[intros ad A;left;destruct(catalog_records _ _ _ _ _ Lists ad A)as(q&k&J&L&U);pose proof(Bounds q k J);lia|].
intros ad k q width A Z;left;pose proof(catalog_limit _ _ _ _ _ Lists ad k q width A Z);lia.
Qed.
End QbpA.
Module QbpB.
Import Base.
Import words.
Import panSem.
Import QaJ Qat QaQ Qa9.
Open Scope N_scope.
Lemma Yh0v {F}(s:state 64 F)(hp:word 64)top r q(X:word 64->N->Prop):Ybl s top q ->Yo q=Yo r -> (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) -> (forall b len,X b len ->w2n b+len<=w2n hp) ->Yau X r ->Yau X q.
Proof.
intros R Address[->|Low]Below Old;[exact Old|].
destruct R as(_&_&_&_&_&_&_&_&pos&next&ls&free&Lay&_).
destruct Lay as((_&Nodes&Ord) &Keys&Ends&_).
intros b len c k Own Seg;specialize(Below b len Own).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- rewrite Address;apply(Old b len _ _ Own);left;auto.
- left;lia.
- left;lia.
- left;lia.
Qed.
End QbpB.
Module QB8.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QasG QaQ QcF QbpB Qa9 Qae Qb5 QcC Qat Qau.
Open Scope N_scope.
Definition Yll {F}(s:state 64 F)bs bo buf(extra:word 64->N->Prop) :=forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix.
Lemma Yh0w {F}(t:state 64 F)bs bo buf(X:word 64->N->Prop) (hp top:word 64)r q ix next: (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) -> (forall b len,X b len ->YU b len buf 64) ->Yau X r ->Yau X ix ->Yn t top ->w2n hp<=w2n top ->Ypu t top bo bo bs q ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo next)) ->YaB t top next ->Yo q=Yo r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->Yo next=Yo ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->Yll t bs bo buf X.
Proof.
intros Bound Buf ReadApart IndexApart Top Rise ReadQ Next ReadyNext QAddr QMove IAddr IMove.
assert(Below:forall b n,X b n ->w2n b+n<=w2n hp)by(intros b n K;exact(proj1(proj2(proj2(Bound b n K))))).
pose proof ReadQ as(_&Field&_&_&_&Rq&_).
intros h a b Ph Ra Nb Sb Rb.
assert(a=q).
{ destruct Ra as(_&Fa&_&_&_&A&_).
apply(Yba t h top a q A Rq);pose proof(proj2 Fa);pose proof(proj2 Field);congruence. }
subst a.
assert(b=next)by(apply(Yba t h top b next(YaQ t h b Rb)(YaQ t top next ReadyNext));rewrite Next in Nb;now injection Nb);subst b.
unfold Yn in Ph,Top;rewrite Top in Ph;injection Ph as<-.
split;[intros b len K;specialize(Bound b len K);lia|split;[exact Buf|split]].
- exact(Yh0v t hp top r q X Rq QAddr QMove Below ReadApart).
- exact(Yh0v t hp top ix next X(YaQ t top next ReadyNext)IAddr IMove Below IndexApart).
Qed.
Lemma Yh0x {F}(s:state 64 F)bs bo buf(X Y:word 64->N->Prop):Yll s bs bo buf X ->(forall b len,Y b len ->X b len) ->Yll s bs bo buf Y.
Proof.
intros Facts Sub h r ix H Ret Name W Ready;destruct(Facts h r ix H Ret Name W Ready)as(Bd&Buf&R&I).
split;[intros b len P;exact(Bd b len(Sub b len P))|split;[intros b len P;exact(Buf b len(Sub b len P))|split]].
- intros b len p k P Sg;exact(R b len p k(Sub b len P)Sg).
- intros b len p k P Sg;exact(I b len p k(Sub b len P)Sg).
Qed.
End QB8.
Module QbpC.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb8d QOH Qb8T Qbv QaJ QcF QcC Qat QZ Qae Qb5 Qa9.
  Definition Yh0y {F}(en t:state 64 F)(buf:word 64):= (forall h0 h,Yn en h0 ->Yn t h ->w2n h0<=w2n h) /\ forall h ix,Yn t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo ix)) ->YaB t h ix ->exists h0 ref,Yn en h0/\FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ref)) /\YaB en h0 ref/\ Yo ix=Yo ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))) /\Yau(fun b len=>b=buf/\len=64)ix.
  Definition Yh0z {F}(t:state 64 F)bs:=forall h st r,Yn t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)) ->YaB t h st ->Ybl t h r ->Yo r=load_table(memory t)bs 72 ->builder_indices_apart r st.
Theorem Yh10 {F}(s t:state 64 F)bs hp top ix next old q:Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yl s bs 72=Word(Yo old) ->YaB s hp old ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo next)) ->YaB t top next ->Yo next=Yo ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->Yl t bs 72=Word(Yo q) ->Ybl t top q -> (q=old \/Yf05 t q) ->Yru s bs ->Yh0z t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class(Pair&Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)) ->YaB t h st ->st=next).
{ intros h st N R;apply(Yba t h top st next(YaQ t h st R)(YaQ t top next Rnext));rewrite Nt in N;now injection N. }
intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yo r=theWord(Yl t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Yba t h top r q Rr Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite<-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Yezf;apply(Yezg s t hp top ix old next Rold Rnext Loc Move).
apply Yezf;apply(Block hp ix old P Nx Rx Rold);change(Yo old=theWord(Yl s bs 72));now rewrite Read.
Qed.
End QbpC.
Module QbpD.
Import Qbp5 Qbp8 Qb7p Qb7s Qboi Qbog Qya Qbos Qboq Qbou.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qan QTp Qbow.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcC QcF Qat Qfi Qau QfS Qae QaD QaT Qa9 QU QY QQ QT QJ QaQ Qb5 QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QaR Qa6 Qayi Qy0 Qag QlC QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD QMF ProtectedGlobal Qac QTp QfO QzC Qht Qb6u.
Import panLang.
Import QasV QarI Q6S QG Qan Qah Qc1 Qai QbOW QHT Qev QboY Qb6v QlC QzC.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qb7m Qlq QEZ QAW QlC Qcr QayR Qfi QasV QasG QasU Qayl QqU QtM QsF Qb7s QvS Qb8g Qbp2 Qaya.
Import Qb8h Qb8i QOH Qag.
Local Example storage_keeps_account_index_binding:forallb(Qag.entry_ok(Yag false)Yht)(functions guestAst)=true/\keeps_key(Yag false)Yht index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QbpA Qb5B Qb8S QB5 QCP QFn QB8 QbpC.
Theorem Yh11 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout(wanted:word 64->Prop):let kept:=Y6G en hp dir registry R ks ns ord half parts records zones in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbA en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) ->Ynr en tx addr -> (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->Yd6 X origin en hp registry R packet ->YlM registry R records zones ->YcW en hp dir parts records zones ->sourceBase<=w2n dir ->accounts_at en hp dir(YtK registry R X)(YAc registry)ks ns ord half ->Ypu en hp bo readout bs r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached index_body en Ycy before ->Ypu before mid bo readout bs q ->Yo q=Yo r ->YFT before(YFN bs q)) -> (forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->(forall b len,kept b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix ->Yau(YuR kept buf)ix ->w2n bs<=w2n(Yo ix) ->Yau kept r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeMS kept buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall b n,YSz ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Yc3 en bs tx buf arr msg owns X ->forall peers:word 64->N->Prop, (forall b len,Y8Z en bs tx msg b len ->peers b len) -> (forall b len,peers b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) -> (forall b len,peers b len ->YU b len buf 64) ->Yau(YuR peers buf)ix ->Yau peers r ->Yau(YeMS peers buf ix)item ->Yru en bs ->YaB en hp r ->Yry en hp parts records zones ix ->(forall b len,YV ix b len ->X b len) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\ Yru t bs/\YWv t bs) /\YbA t msg/\(Ymf en t tx wanted/\YPh en t tx/\Ycf peers en t/\Yll t bs bo buf peers/\Yh0y en t buf/\Yh0z t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut.
destruct(Yh0V input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts&Stable) &Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Men.
destruct(Yh0m input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2&next&Ptr2&Al2&Grow2&Name2&Width2&Ready2&Apart2&Addr2&Origin2) &Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts")).
{ destruct Ts as(_&h&ps&rs&zs&os&fs&idx&P&Dt&_);rewrite(proj1(proj2 Dt)),(proj1(proj2 Dir));reflexivity. }
pose proof(YeyX X(Ygb en t X)origin en t hp registry R packet dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet(w2n stop-w2n packet)msg fence first owns Group Private Dir Db Men AT(ex_intro _ top2(conj Ptr2(conj Al2 Grow2)))Keep2 Dom Byte Names Ts(fun h Ht=>Yeya en t hp h X H Ht))as Reg.
destruct(Yh0u en t hp top2 dir parts records zones ix next Dir CI Men Dom Byte Ptr2(proj1 Grow2)Names(fun b len Dp a C=>Keep2 b len a(or_intror Dp)C)Ready2 Addr2 Origin2)as(more&EndDir&CN).
assert(NextReg:=Yeze t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb en t X)top2 more records zones next Reg EndDir Name2 Width2 CN).
assert(NextCover:named_storage_index_covered t(Ygb en t X)).
{ intros h other PH Ng Rg;assert(other=next)by(apply(Yba t h top2 other next(YaQ t h other Rg)(YaQ t top2 next Ready2));rewrite Name2 in Ng;now injection Ng).
subst other;exact(Yeyb en t hp top2 X ix next H Ptr2 Ready2 Addr2 Origin2 CoverIx). }
pose proof(proj2(Yh0m input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp peers ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Bounds Buffer BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxPeer IxBs RowPeer Both WsLow WC CachePeer CacheBounds CacheApart CacheBuf Entries Run Cut))as AllPeerWords.
assert(PeerWords:Ycf(Yf0A en bs tx msg)en t)by(intros b len a Part W;exact(AllPeerWords b len a(Includes b len(or_introl Part))W)).
assert(OuterWords:YPh en t tx).
{ destruct(proj1 Init)as(_&_&_&_&_&_&_&_&Tx&_);exact(Yh0C en t bs tx msg fence Tx(fun b len a Part W=>AllPeerWords b len a(Includes b len Part)W)). }
assert(Getter:forall g z v,reached index_body en(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh0U input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Cache u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\Yz7 pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj7 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Fresh pre h Site Tb Ph)as(Z&B&Diff0&Live&C&Rest);exists Z;exact(conj B(conj Diff0(conj Live(conj(proj1 Tb)C)))). }
destruct(Yh0s input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first readout hp r addr slot ret D Sys At U Pair Row Before Bo Out H Pal Hi Floor Source A KB ltac:(pose proof(w2n_lt hp);lia)Apart CacheRows HpLow BufLow BufEnd BufAl BsHi BufHi Init Sep K Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Ret&Choice).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))as ReadyQ.
assert(TopEq:h=top2)by(unfold Yn in P,Ptr2;rewrite Ptr2 in P;now injection P);subst h.
destruct storage_keeps_account_index_binding as(Closed&AtKey).
assert(Orig:=Yf0C en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Init(Yao _ _ Closed(_,en)(proj1 Men)AtKey _ _ Run)PeerWords).
pose proof(Yf0D en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Orig Sep0)as SepT.
assert(Bound:YWv t bs).
{ intros h' other P' N' R';assert(other=next)by(apply(Yba t h' top2 other next(YaQ t h' other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;rewrite Addr2;exact IxBs. }
assert(NextPeers:Yll t bs bo buf peers).
{ intros h a other Ph Ra N S G.
assert(h=top2)by(unfold Yn in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
assert(a=q).
{ apply(Yba t top2 top2 a q(proj1(proj2(proj2(proj2(proj2(proj2 Ra))))))ReadyQ).
pose proof(proj2(proj1(proj2 Ra)));pose proof(proj2(proj1(proj2 Ret)));congruence. }
subst a;exact((Yh0w t bs bo buf peers hp top2 r q ix next Bounds Buffer RowPeer(fun b len p w C Sg=>IxPeer b len p w(or_introl C)Sg)Ptr2(proj1 Grow2)Ra Name2 Ready2 Eq Loc Addr2 Origin2)top2 q other Ptr2 Ra N S G). }
assert(Moved:Yh0y en t buf).
{ split.
{ intros h0 h P0 P';unfold Yn in P0,P',H,Ptr2;rewrite H in P0;rewrite Ptr2 in P';injection P0 as<-;injection P' as<-;exact(proj1 Grow2). }
intros h other P' N' R';assert(other=next)by(apply(Yba t h top2 other next(YaQ t h other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;exists hp,ix;refine(conj H(conj Id(conj Ready(conj Addr2(conj Origin2 _))))).
intros b len p w Bf Sg;exact(Apart2 b len p w(or_intror Bf)Sg). }
pose proof(Yh10 en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Sep0)as Row72.
refine(conj(conj _(conj NextReg(conj NextCover(conj SepT Bound))))(conj Stable(conj Obs(conj OuterWords(conj AllPeerWords(conj NextPeers(conj Moved Row72))))))).
apply(Yf0B en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp r readout ret Men Run Init(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Work PeerWords H Row);exists top2,q;auto.
Qed.
End QbpD.
Module QbpE.
Import QhJ Qkk QaQ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcM.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcC Qat QbO QeX Qc2 Qau QfS Qae QaT Qa9 QT QJ QaL QaQ Qb5 QiN QdO Qbm QbE QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QcM Qaa QiN QbO Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbm QbE Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qaa Qb6u.
Import panLang.
Import QbOW QboY Qb6v.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qb7m QAW QasG Qayl Qaya QqU QtM QsF Qb82 Qb7n Qb7o Qboa QeH QvS Qlq QEZ QB5 QFn QeX.
Theorem YVS {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->exists origin registry R ks ns ord half parts records zones hp row st,let kept:=Y6G en hp dir registry R ks ns ord half parts records zones in FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) /\Yaw st=60/\Yry en hp parts records zones st/\ Yn en hp/\Yd6 X origin en hp registry R packet/\YlM registry R records zones/\ YcW en hp dir parts records zones/\sourceBase<=w2n dir/\accounts_at en hp dir(YtK registry R X)(YAc registry)ks ns ord half/\ Yan en bs 72(Yo row) /\YaB en hp row/\Yaw row=20/\table_stride row=24/\ YxE dir records zones(w2n bs) /\YcP parts records zones buf 64/\ Yau kept row/\Ypu en hp bo bo bs row/\w2n bs+80<=w2n(Yo row) /\ forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b/\YU b len buf 64.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &st&Named&SizeSt&ProtectedSt) &IX) (_&Xbuf&Prefix&Index&_)Bound End BsLow BoLow BoFit.
destruct Accounts as(_&Addr&AC);destruct(YGp en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv en bs _ _ YaL B Member)as(xs&row&ys&Eq&Slot&W&Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:YxE dir records zones(w2n bs)).
{ destruct Floor as(D&Rec&Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:YcP parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
exists origin,registry,R,ks,ns,ord,half,parts,records,zones,hp,row,st;cbn zeta;split;[exact Named|split;[exact SizeSt|split;[exact ProtectedSt|]]].
refine(conj H(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj Slot(conj RR(conj W(conj Str(conj Lo(conj Buf _)))))))))))).
split.
- intros b len p size Kept Piece.
exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- set(regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Owned:regular bo 72)by(unfold regular,YdP,YbE,journal_output_regions,YLt;auto 12).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
pose proof(proj2(proj1 G row InR))as Apart.
assert(Outside:YoY bo 72(Yo row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))(Yde(table_arrays_at row))(table_stride row)).
{ repeat split;apply(Apart bo 72 _ _ Owned);unfold YV,YIi,Yr5;auto 8. }
pose proof Runtime as(h&os&fs&ws&HP&A&Max&BL&TL&MF&Fst&Limit0&Bs&_).
unfold Yn in HP,H;rewrite H in HP;injection HP as<-.
split.
+unfold Ypu;refine(conj Bs(conj Slot(conj BsLow(conj _(conj _(conj(YaQ en hp row RR)(conj Str(conj Outside(conj _ _)))))))));try lia.
*intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*intros b len a Piece Cell E;subst a;pose proof(Apart bo 72 b len Owned Piece);unfold YD in Cell;rewrite Yq in Cell by lia;unfold YU in*;lia.
+split.
*pose proof(Apart(n2w 88)(w2n bs+80-88)(Yo row)88 Pref(or_introl(conj eq_refl eq_refl)))as Past;unfold YU in Past;change(w2n(n2w 88:word 64))with 88 in Past;pose proof(proj1 RR)as RowLow;change sourceBase with 2701131776 in RowLow;lia.
*intros b len Kept;destruct(YeyU X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L&Size&Last).
refine(conj L(conj Size(conj Last(conj _ _)))).
-- exact(Yeyv X origin en hp dir registry R ks ns ord half parts records zones packet(w2n bs)(w2n arr+128-88)Group AT Dir Lo Prefix ltac:(lia)b len Kept).
-- exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept).
Qed.
End QbpE.
Module QbpF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import QlC Qau QaT Qab Qb5 QaJ Qae QcF Qpl Qbi Qa0 Qbm Qat QZ Qbh Qb3q Qbv QbpC Qyq.
  Definition YQ5(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:= (b=bs/\len=72) \/(b=tx/\len=72) \/exists q,List.In q rows/\YV q b len.
Lemma Yh12:forall spec,List.In spec block_rows ->record_offset spec+8<=72.
Proof. intros spec I;cbn[block_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma Yh13 {F}(s t:state 64 F)hu h bs tx rows:memaddrs t=memaddrs s ->be t=be s ->w2n hu<=w2n h ->Ycf(YQ5 bs tx rows)s t -> (forall r,List.In r rows ->Ybl s hu r) ->forall r,List.In r rows ->Ybl t h r.
Proof.
intros D Be Le Keep Rd r In;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ymt s t hu h _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In S))))C).
Qed.
  Theorem Yh14 {F}(s t:state 64 F)bs tx buf arr hu os0 r72 fs:memaddrs t=memaddrs s ->be t=be s ->Yn s hu ->List.Forall2(YaU s bs)block_rows os0 ->YaU s bs YaL r72 ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r((os0++[r72])++fs) ->Ybl s hu r) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hu ->Ycf(YQ5 bs tx(os0++fs))s t ->Yh0y s t buf ->Yh0z t bs ->Yjp s bs tx buf arr ->Yjp t bs tx buf arr.
Proof.
intros D Be Hu Bl0 B72 Tr Rd BsBuf BufTx TxHu Keep(Grow&Moved)Row72 P h' old' fresh' ix H' B' T' R' G' I'.
destruct(Moved h' ix H' G' I')as(h0&ref&H0&G0&I0&Addr&Rel&Buf).
unfold Yn in H0,Hu;rewrite Hu in H0;injection H0 as<-.
assert(Bl:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact Bl0|constructor;[exact B72|constructor]]).
destruct(P hu(os0++[r72])fs ref Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hu h' Hu H')as Le.
assert(Lift:forall b len,w2n b+len<=w2n hu ->(forall c k,YV ref c k ->YU b len c k) ->forall c k,YV ix c k ->YU b len c k).
{ intros b len E A c k S;destruct(Yenc t hu h' ref ix c k I' Addr Rel S)as[O|Hi];[exact(A c k O)|left;lia]. }
assert(Kept:forall r,List.In r(os0++fs) ->Ybl t h' r).
{ apply(Yh13 s t hu h' bs tx(os0++fs)D Be Le Keep).
intros r In;apply Rd;apply List.in_app_iff in In;apply List.in_app_iff;destruct In as[In|In];[left;apply List.in_app_iff;now left|now right]. }
assert(KeepRec:forall base,(base=bs \/base=tx) ->forall a,YD base 72 a ->memory t a=memory s a).
{ intros base[->| ->]a C;[exact(Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)|exact(Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)]. }
pose proof(w2n_lt buf);pose proof(w2n_lt hu).
assert(Bt:List.Forall2(YaU t bs)block_rows os0)by(exact(Y6r s t bs block_rows os0 72 D ltac:(lia)Yh12(KeepRec bs(or_introl eq_refl))Bl0)).
assert(Tt:List.Forall2(YaU t tx)tx_rows fs)by(exact(Y6r s t tx tx_rows fs 72 D ltac:(lia)Yf0H(KeepRec tx(or_intror eq_refl))Tr)).
destruct(List.Forall2_app_inv_l _ _ B')as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t h' h' bs block_rows o1 os0 B1 Bt);[intros r I;apply R';apply List.in_app_iff;left;apply List.in_app_iff;now left|].
intros r I;apply Kept;apply List.in_app_iff;now left. }
assert(E2:fresh'=fs).
{ apply(YtW t h' h' tx tx_rows fresh' fs T' Tt);[intros r I;apply R';apply List.in_app_iff;now right|].
intros r I;apply Kept;apply List.in_app_iff;now right. }
subst o1 fresh'.
split;[rewrite Addr;exact S1|split;[|exact Buf]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- apply(Lift(n2w 88)(w2n bs+80-88)ltac:(change(w2n(n2w 88:word 64))with 88;lia) (fun c k=>S2 _ _ c k(or_introl(conj eq_refl eq_refl)))c k Sg).
- apply(Lift tx 72 ltac:(lia) (fun c k=>S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl))))c k Sg).
- apply List.in_app_iff in In;destruct In as[In|In];[apply List.in_app_iff in In;destruct In as[In|[->|[]]]|].
+assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;now left).
destruct(Rd p Ip)as(L&W&Wide&Live).
destruct(YcE s hu _ _ _ _ Live L Wide b len PS)as(_&_&End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS)))))c k Sg).
+assert(At:Yo p=load_table(memory t)bs 72).
{ destruct Br as((_&Slot) &_);assert(O:record_offset YaL=72)by(vm_compute;reflexivity).
rewrite O in Slot;change(Yo p=theWord(Yl t bs 72));rewrite Slot;reflexivity. }
assert(Ip:List.In p((os0++[p])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
exact(Row72 h' ix p H' G' I'(R' p Ip)At b len c k PS Sg).
+assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;now right).
destruct(Rd p Ip)as(L&W&Wide&Live).
destruct(YcE s hu _ _ _ _ Live L Wide b len PS)as(_&_&End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS)))))c k Sg).
Qed.
Import QaR QasG.
Lemma Yh15(os0 fs:list table_instance)r72 q:List.In q(os0++fs) ->List.In q((os0++[r72])++fs).
Proof. intros I;apply List.in_app_iff in I;apply List.in_app_iff;destruct I as[I|I];[left;apply List.in_app_iff;now left|now right]. Qed.
  Theorem Yh16 {F}(s:state 64 F)bs tx buf arr msg fence first owns bo:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->owns tx 72 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yjp s bs tx buf arr ->exists hu os0 r72 fs,Yn s hu/\List.Forall2(YaU s bs)block_rows os0/\YaU s bs YaL r72/\ List.Forall2(YaU s tx)tx_rows fs/\(forall r,List.In r((os0++[r72])++fs) ->Ybl s hu r) /\w2n tx+72<=w2n hu/\ (forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,YQ5 bs tx(os0++fs)b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,YQ5 bs tx(os0++fs)b len ->YU b len buf 64) /\Yau(YQ5 bs tx(os0++fs))r/\Yau(YQ5 bs tx(os0++fs))ix).
Proof.
intros(hu&os&fs&ws&Hu&_&_&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&_&Gr&Uniq&_)Pre Bf Tx Low BsBuf BufTx P.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os0&o2&B0&B2& ->).
inversion B2 as[|spec r72 sl ol B72 Bnil];subst.
inversion Bnil;subst.
assert(InAll:forall r,List.In r((os0++[r72])++fs) ->List.In r(((os0++[r72])++fs)++ws))by(intros r I;apply List.in_app_iff;now left).
assert(Rd:forall r,List.In r((os0++[r72])++fs) ->Ybl s hu r)by(intros r I;exact(proj1(proj1 Gr r(InAll r I)))).
assert(Ap:forall r,List.In r((os0++[r72])++fs) ->Yau owns r)by(intros r I;exact(proj2(proj1 Gr r(InAll r I)))).
assert(I72:List.In r72((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
assert(Distinct:forall q,List.In q(os0++fs) ->Yo r72<>Yo q).
{ intros q I E.
rewrite !List.map_app,<-!List.app_assoc in Uniq;cbn[List.app List.map]in Uniq.
apply(List.NoDup_remove_2 _ _ _ Uniq).
apply List.in_app_iff in I;rewrite E;destruct I as[I|I];apply List.in_app_iff;[left;now apply List.in_map|right;apply List.in_app_iff;left;now apply List.in_map]. }
assert(Above:forall q b len,List.In q((os0++[r72])++fs) ->YV q b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\88<=w2n b/\24<=len).
{ intros q b len I S;destruct(Rd q I)as(L&W&Wide&Live).
destruct(YcE s hu _ _ _ _ Live L Wide b len S)as(B1&B3&B4).
pose proof(Ap q I _ _ b len Pre S)as A;unfold YU in A;change(w2n(n2w 88:word 64))with 88 in A;lia. }
assert(O:record_offset YaL=72)by(vm_compute;reflexivity).
assert(TxHu:w2n tx+72<=w2n hu)by lia.
exists hu,os0,r72,fs;refine(conj Hu(conj B0(conj B72(conj Tr(conj Rd(conj TxHu _)))))).
intros hp r ix H Ret Name Size Ready.
unfold Yn in H,Hu;rewrite Hu in H;injection H as<-.
assert(r=r72).
{ destruct Ret as(_& (_&Slot) &_&_&_&RdR&_).
destruct B72 as((_&G72) &_);rewrite O in G72.
apply(Yba s hu hu r r72 RdR(Rd r72 I72));rewrite Slot in G72;now injection G72. }
subst r.
destruct(P hu(os0++[r72])fs ix Hu Bl Tr Rd Name Ready)as(S1&S2&S3).
split;[|split;[|split]].
- intros b len[(-> & ->)|[(-> & ->)|(q&I&S)]];[lia|lia|].
destruct(Above q b len(Yh15 os0 fs r72 q I)S);lia.
- intros b len[(-> & ->)|[(-> & ->)|(q&I&S)]];unfold YU;[lia|lia|].
pose proof(Ap q(Yh15 os0 fs r72 q I)buf 64 b len Bf S)as A;unfold YU in A;lia.
- intros b len c k K Sc;pose proof(Above r72 c k I72 Sc)as(Cb&_).
destruct K as[(-> & ->)|[(-> & ->)|(q&I&S)]].
+unfold YU;lia.
+exact(Ap r72 I72 tx 72 c k Tx Sc).
+exact(proj2 Gr r72 q(InAll r72 I72)(InAll q(Yh15 os0 fs r72 q I))(Distinct q I)b len c k S Sc).
- intros b len c k K Sc;destruct K as[(-> & ->)|[(-> & ->)|(q&I&S)]].
+pose proof(S2(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))Sc)as A;unfold YU in A|-*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+exact(S2 tx 72 c k(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
+exact(S2 b len c k(or_intror(or_intror(ex_intro _ q(conj(Yh15 os0 fs r72 q I)S))))Sc).
Qed.
End QbpF.
Module QbpG.
Import QboW Qboi Qbog Qya Qbos Qboq Qbou Qbov.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QZ Qan QTp Qbow.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcF Qat Qbi QbO Qa0 Qfi Qau QfS Qae QaJ QaD QaT Qa9 QU QY QT QJ QZ QaQ Qb5 QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QiN QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbi Qbm QbE Qa0 Qa9 Qa6 Qayi Qy0 Qag QlC QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD QMF ProtectedGlobal Qaa QTp QfO QzC Qht Qb6u.
Import panLang.
Import QasV Q6S QG Qan Qc1 Qai QbOW Qev QboY Qb6v QlC QzC.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qlq QEZ QAW QlC Qfi QasV QasG QasU Qayl Qaya Qboa QvS Qbob Qb7o Qbox Qboy QbR QbNY Qcr Qbp3 Qb7s QbpD QCP QbpE QB5 QOH Qbv QB8 QbpC QbpF QhN Qaz.
  Definition scan_extra {F}(en:state 64 F)bs tx arr(X:word 64->N->Prop)b len:Prop:=X b len \/ (b=YE bs/\len=Yds(YE bs)arr) \/exists h os r72 fs,Yn en h/\ List.Forall2(YaU en bs)block_rows os/\YaU en bs YaL r72/\ List.Forall2(YaU en tx)tx_rows fs/\ (forall r,List.In r((os++[r72])++fs) ->Ybl en h r) /\ YQ5 bs tx(os++fs)b len.
Import Qr3.
  Definition YuN {F}(en:state 64 F)sources b len:Prop:=Yc9 sources b len \/exists h ix,Yn en h/\FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) /\ YaB en h ix/\YV ix b len.
Definition Yh17 {F}(en:state 64 F)hp bs tx arr buf msg dir packet X scope r item:Prop:= (forall b len,YV item b len ->w2n b+len<=w2n bs) \/ (Yau(YV item)r/\Yau(fun b len=>b=buf/\len=64)item/\ Yau(Y8Z en bs tx msg)item/\ (forall b len,w2n bs<=w2n b ->scan_extra en bs tx arr scope b len ->forall p width,YV item p width ->YU b len p width) /\ Ygzz en hp bs buf dir packet X r item).
Definition YP5 {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)(X scope:word 64->N->Prop):Prop:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in forall hp r ix,Yn en hp ->Ypu en hp bo bo bs r ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix ->exists addr slot ws item,Ya en(strlit "addr")addr/\Ya en(strlit "key")slot/\ (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) /\ (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) /\ (forall before mid q,reached index_body en Ycy before ->Ypu before mid bo bo bs q ->Yo q=Yo r ->YFT before(YFN bs q)) /\ sourceBase<=w2n ws/\ YbY en hp ws item/\ (w2n ws+40<=w2n bs/\Yh17 en hp bs tx arr buf msg dir packet X scope r item) /\Yau(YV ix)item/\ Ya1 start ws/\ let peers:=Y8Z en bs tx msg in Yau(YuR peers buf)ix.
Theorem Yh18 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(extra scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en hp st ->w2n bs<=w2n(Yo st)) ->Yru en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) -> (forall hp r ix,Yn en hp ->Ypu en hp bo bo bs r ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix) -> (forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\Yru t bs/\YWv t bs) /\YbA t msg/\(Ymf en t tx wanted/\YPh en t tx/\Ycf extra en t/\Yll t bs bo buf extra/\Yh0y en t buf/\Yh0z t bs/\Ycf(Y8Z en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:Yo r=load_table(memory en)bs 72)by(change(Yo r=theWord(Yl en bs 72));now rewrite(proj2 Bind)).
pose proof(YCx r ix(proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
assert(SepBuf:forall b n,YFN bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybv en bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof WC as(_&_&_&WsBefore&Base&Wide&Stride&Contents).
assert(Bounds:forall b n,YV item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(exact(Yh1 _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds(Yo item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b len[(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(Yh0D en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,Y8Z en bs tx msg b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,Y8Z en bs tx msg b len ->YU b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:Yau(Y8Z en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(Yh0W en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:Yau(YSz ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,YSz ws item b n ->YU b n buf 64).
{ intros b len[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[_[B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold YU in*;lia]]. }
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB&EA&ER&EI).
set(combined:=fun b len=>Y8Z en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len[C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->YU b len buf 64)by(intros b len[C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:Yau combined r)by(intros b len p w[C|C]Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:Yau(YuR combined buf)ix).
{ intros b len p w[[C|C]|Buf]Sg;[exact(PI b len p w(or_introl C)Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf)Sg)]. }
enough(Post:(Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\Yru t bs/\YWv t bs) /\YbA t msg/\Ymf en t tx wanted/\YPh en t tx/\Ycf combined en t/\Yll t bs bo buf combined/\Yh0y en t buf/\Yh0z t bs).
{ destruct Post as(Wfinal&SepFinal&ObsFinal&OuterFinal&KeepFinal&FactsFinal&MovedFinal&ApartFinal);exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj(fun b len a E C=>KeepFinal b len a(or_intror E)C) (conj(Yh0x t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E)C))))))))). }
assert(Select:Ygzy en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_&_&_&_&Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold YU;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin&registry&R&ks&ns&ord&half&parts&records&zones&Group&Priv&Dir&Db&AT&CProt&Apart&CacheFrame&PrivateBounds).
refine(Yh11 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia)H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia)ltac:(lia)ltac:(lia)Al ltac:(lia)Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined(fun _ _ C=>or_introl C)CB CA CI CR _ Separation Ready(conj Live CProt)(Covers hp ix H Name Live)Run Cut).
- intros b len C;destruct(PrivateBounds b len C)as(L&K&E&Before0&_);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width[C|(-> & ->)]SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+exact(PI buf 64 p width(or_intror(conj eq_refl eq_refl))SegI).
- intros b len p width[[C|(-> & ->)]|I]Which.
+exact(CacheFrame b len p width C Which).
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(YfvP input ctxt s0 k sys before cache h lower ws item D Sys(reached_trans _ _ _ _ _ _ At Path)U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width[[C|(-> & ->)]|I]Which.
+pose proof(CB b len C)as(_&_&_&BL0);destruct CacheSeg as[L|(_&_&Peers&More&_)];[specialize(L p width Which);unfold YU;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
Qed.
End QbpG.
Module QbpH.
Import list.
Import pan_commonProps.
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
Import Qju QbOf Qbm Qb5 Qas QZ QbpG QcF QhN QqA QasG QayF Qau Qat Qaz QboX Qboi QaT.
Open Scope N_scope.
  Theorem Yh19 {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix:YbV en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YlC pl bs msg item ->Ypu en hp bo bo bs r ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo ix)) ->w2n bs<=w2n(Yo ix) -> (forall p k,YV item p k ->w2n msg+176<=w2n p ->forall b len,YV ix b len ->YU b len p k) ->w2n bs<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=w2n(YE bs) ->w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n msg ->Yau(YuN en sources)item ->Yau(YV item)r/\Yau(fun b len=>b=buf/\len=64)item/\ Yau(Y8Z en bs tx msg)item/\ Yau(scan_extra en bs tx arr(YuN en sources))item.
Proof.
intros(_&_&_&h&os&fs&warm& (_&_&_&Bt&Tf&Fm&_&_&_&_&Bl&Tr&Wa&Gr&_) &Cache)Loc(_& (_&Field) &_&_&_&R&_)Name IxLo IxHi BufLo BufHi KeyLo KeyHi ArrHi Live.
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n msg+176 ->forall p k,YV item p k ->YU b len p k).
{ intros b len L U p k Seg;specialize(Loc p k Seg);unfold YU;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yau(YV q)item).
{ intros q I;apply YCx;intros b len p k S;apply(Cache q I b len p k(or_intror S)). }
split.
{ destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yl en bs 72=Word(Yo q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Yba en h hp q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YCx _ _(Rows r I)). }
split;[intros b len p k(-> & ->);apply Band;lia|split].
- intros b len p k[Peer|(h0&q&Ready&Slot&Seg)]Piece.
+destruct(Yh02 en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]];try solve[apply Band;[lia|lia|exact Piece]].
*destruct(Loc p k Piece)as[(_&L)|High];[right;lia|exact(IxHi p k Piece High _ _(or_introl(conj eq_refl eq_refl)))].
*apply(Rows q I _ _ p k);[left;auto|exact Piece].
+destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yl en tx 32=Word(Yo src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Yba en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- intros b len p k[Scope|[(-> & ->)|(h0&old&r72&fresh&Ptr&B&B72&T&Rd&Keep)]]Piece.
+exact(Live _ _ _ _ Scope Piece).
+apply Band;[lia|unfold Yds;lia|exact Piece].
+assert(E:old++[r72]=os).
{ refine(Yif en h0 h bs(block_rows++[YaL]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(Yif en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q&I&Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
refine(Rows q _ b len p k Seg Piece).
rewrite<-E,<-G;repeat rewrite in_app_iff in*;tauto.
Qed.
End QbpH.
Module QbpI.
Import Qau.
Import list.
Import pan_commonProps.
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
Import QaD Qju QbpH QboW QbOf Qb5 Qas Qb3 QbpG Qba Qlq QasG Qat Qaz QvS Qae Qa9 Qcr.
Open Scope N_scope.
  Definition Yh1A {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YbY en bs ws item \/ ((exists kb,YbV en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ YlC pl bs msg item/\Yau(YuN en sources)item/\ (forall h ix,Yn en h ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo ix)) ->YaB en h ix ->forall p k,YV item p k ->w2n msg+176<=w2n p ->forall b len,YV ix b len ->YU b len p k) /\ Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yh00 en bs dir packet X item)).
Theorem Yh1B {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yc3 en bs tx buf arr msg owns X ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->88<=w2n bs ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yn en hp ->Ypu en hp bo bo bs r ->Yh1A en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->YbY en hp ws item/\Yh17 en hp bs tx arr buf msg dir packet X(YuN en sources)r item.
Proof.
intros owns Work(Lo&Hi)End Bs Floor Buf Tx H Ret[Early|((kb&Prefix) &Loc&Live&Index&Reg)].
- destruct Early as(Name&Slot&W&Space&L&Width&Wide&Contents).
split.
+pose proof(proj1(proj2(proj2(proj2 Ret))))as Limit.
refine(conj Name(conj Slot(conj W(conj Space(conj L(conj Width(conj Wide _))))))).
destruct Contents as(Min&Ak&An&Ao&E&Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia.
+left;intros b len I;pose proof(Yh1 en bs _ _ _ _ Contents L Wide b len I);lia.
- pose proof(proj1 Prefix)as(h&Ph&_&_&_&Cache).
assert(h=hp)by(unfold Yn in H,Ph;rewrite H in Ph;now injection Ph);subst h.
pose proof Reg as((h&_&_&_&_&_&_&_&Tf&Fm&_) &top&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&Name&_&Low&Ready&_).
destruct(Yh19 en hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix Prefix Loc Ret Name ltac:(lia)(Index top ix Ptr Name Ready)ltac:(lia)Tx ltac:(lia)ltac:(lia)ltac:(lia)Live)as(Read&Scratch&Peers&More).
split;[exact Cache|right].
exact(conj Read(conj Scratch(conj Peers(conj(fun b len(_:w2n bs<=w2n b)C p w=>More b len p w C) (Yh01 en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor Bs H Ret))))).
Qed.
End QbpI.
Module QbpJ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdO QaD Qbm Qb5 Qas QeH QeX QT QeB Qb3 Qaa Qbi QbO QcF QTp Qlq QMF Qbh QaJ Qau Qat QayT QfA Qae Qa9 Qa0 QcC.
Open Scope N_scope.
Import panLang.
Definition Yh1C {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix b len:Prop:= (b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/ (b=pl/\len=64) \/ (b=bo/\len=72) \/YeW s hp dir parts records zones b len \/YV ix b len \/exists os fs ws q,List.Forall2(YaU s bs)(block_rows++[YaL])os/\ List.Forall2(YaU s tx)tx_rows fs/\List.Forall2(YaU s msg)message_access_rows ws/\ Ydn s hp owns((os++fs)++ws) /\List.In q((os++fs)++ws) /\YV q b len.
Lemma Yh1D {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:Yn s hp ->Yj7 s bs tx msg owns(Yh1C s hp bs tx msg pl bo owns dir parts records zones ix).
Proof.
intros Hp h os fs ws H B T W G a[C|[C|[C|(q&b&n&I&S&C)]]].
- exists bs,80;split;[left;auto|exact C].
- exists tx,72;split;[right;left;auto|exact C].
- exists msg,176;split;[right;right;left;auto|exact C].
- assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
exists b,n;split;[do 7 right;exists os,fs,ws,q;auto 8|exact C].
Qed.
Lemma Yh1E {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->forall a,Yf6 pl bo a ->exists b n,Yh1C s hp bs tx msg pl bo owns dir parts records zones ix b n/\YD b n a.
Proof.
intros P B a[<-|[<-|[<-|[<-|[]]]]].
all:first[exists pl,64;split;[do 3 right;left;auto|unfold YD;rewrite Yq by lia;lia] |exists bo,72;split;[do 4 right;left;auto|unfold YD;rewrite Yq by lia;lia]].
Qed.
Lemma Yh1F {F}(s:state 64 F)hp bs tx msg pl bo(arr:word 64)buf(owns:word 64->N->Prop)dir parts records zones ix floor:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->YcW s hp dir parts records zones ->YxE dir records zones floor ->w2n bs<=floor ->YcP parts records zones buf 64 ->YaB s hp ix ->w2n arr+128<=w2n(Yo ix) ->Yau(fun b n=>b=buf/\n=64)ix ->forall b len,Yh1C s hp bs tx msg pl bo owns dir parts records zones ix b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n pl<=w2n b/\YU b len buf 64.
Proof.
intros L P B O A K T M Prefix Buffer Dir Floor BF(Cov&Rows&Lists)R Low Ap b len C.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(os&fs&ws&q&_&_&_&G&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yon s hp dir parts records zones Dir b len D).
pose proof(Ywb s hp dir parts records zones floor Cat Floor b len D).
pose proof(YDN s hp dir parts records zones buf 64 Cat Cov Rows Lists b len D);unfold YU in*;lia.
- pose proof(ready_segments_above s hp ix R b len I).
destruct R as(Base&_&Wide&Live).
pose proof(Yh1 _ _ _ _ _ _ Live Base Wide b len I).
pose proof(Ap buf 64 b len(conj eq_refl eq_refl)I);unfold YU in*;lia.
- destruct(proj1 G q J)as((Base&_&Wide&Live) &Away).
pose proof(YcE s hp _ _ _ _ Live Base Wide b len S).
pose proof(Away _ _ _ _ Prefix S)as Before.
pose proof(Away _ _ _ _ Buffer S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Before;lia.
Qed.
  Definition Y4n {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64) (P:(word 64->N->Prop)->Prop):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->P(Yh1C s hp bs tx msg pl bo owns dir parts records zones ix)).
Lemma Yh1G {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s hp ->Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->exists X,P X/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n pl<=w2n b/\YU b len buf 64) /\ Yj7 s bs tx msg owns X/\ YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,Yf6 pl bo a ->exists b n,X b n/\YD b n a).
Proof.
intros owns L A B O K T F0 Hp(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&PropX) &Last).
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof Runtime as(th&os&fs&ws&Ptr&_&_&_&TL&MF&Fst&Limit&_).
assert(th=hp)by(unfold Yn in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst th.
pose(X:=Yh1C s hp bs tx msg pl bo owns dir parts records zones ix).
exists X;split;[exact(PropX ix Name Ready)|split].
- assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Buffer:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
exact(Yh1F s hp bs tx msg pl bo arr buf owns dir parts records zones ix floor L A B O K T ltac:(lia)ltac:(lia)Prefix Buffer Dir Floor F0(proj1(proj2(proj2(proj2 Regions))))Ready Start Scratch).
- split;[exact(Yh1D s hp bs tx msg pl bo owns dir parts records zones ix Hp)|split].
+split;[exact Runtime|exists hp,parts,records,zones,old,fresh,ix].
do 17(split;[assumption|]);split;[split;[exact Heat|intros b len C;do 5 right;left;exact C]|exact Last].
+split.
*intros q N R b len Seg.
rewrite Name in N;injection N as E.
assert(ix=q)by(exact(Yba s hp hp ix q(YaQ s hp ix Ready)(YaQ s hp q R)E)).
subst q;do 6 right;left;exact Seg.
*exact(Yh1E s hp bs tx msg pl bo owns dir parts records zones ix ltac:(pose proof(w2n_lt bs);lia)ltac:(pose proof(w2n_lt arr);lia)).
Qed.
End QbpJ.
Module QbpK.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD Qju QbpJ QbOf Qb5 Qas QeH QeX QeB Qb3 QcF Qlq QqA Qau Qat QayT Qae QcC Qcr.
Open Scope N_scope.
Import panLang.
  Definition Yh1H {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists kb,YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ YlC pl bs msg item/\ Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>forall p k,YV item p k ->w2n msg+176<=w2n p ->YcP ps rs zs p k/\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b len,YV ix b len ->YU b len p k).
Theorem Yh1I {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yh1H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->exists h,Yn s h/\YbY s h ws item/\ Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item).
Proof.
intros PL BS BO A T Lo((kb& (h&Ptr&_&_&_&Ready) &_&_&top&os&fs&ws0& (_&_&_&Bt&Tf&Fm&_&_&_&_&B&Tr&W&Group&_) &Peers) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Far) &Last).
exists h;split;[exact Ptr|split;[exact Ready|]].
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Loc p k Seg)as Place.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
destruct Place as[Low|High].
+pose proof(Ywb s hp dir parts records zones floor Cat Floor b len D);right;lia.
+destruct(proj1(Far p k Seg High))as(Cov&Rec&Lists).
pose proof(YDN s hp dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- destruct Place as[Low|High];[|exact(proj2(Far p k Seg High)ix N R b len I)].
rewrite Name in N;injection N as E.
assert(index=ix)by(exact(Yba s hp hp index ix(YaQ s hp index Live)(YaQ s hp ix R)E)).
subst ix;pose proof(ready_segments_above s hp index R b len I);right;lia.
- assert(oo=os)by(apply(Yif s hp top bs _ _ _ B0 B);intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yif s hp top tx _ _ _ T0 Tr);intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws0)by(apply(Yif s hp top msg _ _ _ W0 W);intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(Peers q J p k b len(or_intror Seg)S);unfold YU in*;lia.
Qed.
Import QfO Qa9 Qbh.
Theorem Yh1J {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->88<=w2n pl ->w2n pl+64<=w2n ws ->YbY s bs ws item ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) ->exists h,Yn s h/\YbY s h ws item/\ Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item).
Proof.
intros PL BS BO A T Lo L Early(Name&Slot&W&Space&Low&Width&Wide&Contents) (Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Named&Size&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&Heat&Last).
pose proof Runtime as(top&_&_&_&Ptr&_&_&Bt&Tf&Fm&M&End&_).
assert(top=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
exists hp;split;[exact H|split].
{ refine(conj Name(conj Slot(conj W(conj Space(conj Low(conj Width(conj Wide _))))))).
destruct Contents as(Min&Ak&An&Ao&E&Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia. }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Yh1 s bs _ _ _ _ Contents Low Wide p k Seg).
pose proof(ready_segments_above s bs item(conj Low(conj Width(conj Wide Contents)))p k Seg).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Ywb s hp dir parts records zones floor Cat Floor b len D);right;lia.
- rewrite Named in N;injection N as E.
assert(index=ix)by(exact(Yba s hp hp index ix(YaQ s hp index Live)(YaQ s hp ix R)E)).
subst ix;pose proof(ready_segments_above s hp index R b len I);right;lia.
- pose proof(proj2(proj1 Gr q J)(n2w 88)(w2n bs+80-88)b len ltac:(left;left;left;do 5 right;auto)S)as Away.
destruct(proj1(proj1 Gr q J))as(Base&_&WideQ&LiveQ).
pose proof(YcE s hp _ _ _ _ LiveQ Base WideQ b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End QbpK.
Module QbpL.
Import list.
Import pan_commonProps.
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
Import QaD Qju QboW QbOf Qb5 Qas Qb3 QbpG Qlq Qat Qae Qa9 Qcr.
Open Scope N_scope.
Import QbpI QbpK Qau.
  Definition Yh1K {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(w2n pl+64<=w2n ws/\YbY en bs ws item) \/ ((exists kb,YbV en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ YlC pl bs msg item/\Yau(YuN en sources)item/\ (forall h ix,Yn en h ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo ix)) ->YaB en h ix ->forall p k,YV item p k ->w2n msg+176<=w2n p ->forall b len,YV ix b len ->YU b len p k) /\ Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yh00 en bs dir packet X item)).
Theorem Yh1L {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:Yh1K en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->Yh1A en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item/\ ((w2n pl+64<=w2n ws/\YbY en bs ws item) \/Yh1H en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item).
Proof.
intros[Early|(Prefix&Loc&Live&Index&Reg)].
- split;[left;exact(proj2 Early)|now left].
- split;[right;exact(conj Prefix(conj Loc(conj Live(conj Index Reg))))|right].
destruct Reg as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&_&Far) &Last).
split;[exact Prefix|split;[exact Loc|split;[exact Runtime|]]].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros p k J L;split;[|intros q N R;exact(Index hp q H N R p k J L)].
destruct(Far p k J)as[Low|(_&Clear)];[|exact Clear].
destruct Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_);lia.
Qed.
End QbpL.
Module QbpM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qzj QbpL QboW QbOf Qb5 Qas QB8 Qb3 QbpG Qba Qlq QasG QaR Qau Qat Qaz Qyq QayT Qr3 Qae Qcr.
Open Scope N_scope.
Import alignment.
Import Parameters.
Definition Yh1M {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(w2n pl+64<=w2n ws/\YbY en bs ws item) \/ ((exists h,Yn en h/\YbY en h ws item) /\YlC pl bs msg item/\ Y7 en bs tx msg fence first(YdL msg item) /\ (forall p k,YdL msg item p k -> (forall b len,YuN en sources b len ->YU b len p k) /\ forall h ix,Yn en h ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo ix)) ->YaB en h ix ->forall b len,YV ix b len ->YU b len p k) /\ Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yh00 en bs dir packet X item)).
Theorem Yh1N {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r:sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->Yaj bs tx ->w2n bs<=w2n arr+128 ->Yjp s bs tx buf arr ->Yll s bs bo buf(Yc9 sources) ->Yn s hp ->Ypu s hp bo bo bs r ->Yh1M s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->Yh1K s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Low End Key Bound Prot Peers Ptr Ret[Cold|((top&P&Ready) &Loc&High&Gap&Reg)];[now left|right].
split;[exists(YE bs);exact(YgxJ s bs pl rows n bo arr tx log buf msg fence first packet stop ws item top Low End Key P Ready Loc(proj1 Reg)High)|].
split;[exact Loc|split;[|split;[|exact Reg]]].
- destruct Reg as(_&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bd&Regions& (_& (_&st&Named&Size&Live&_) &_) &Last).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
intros b len p k C J;destruct(Loc p k J)as[(_&E)|A];[right|exact(proj1(Gap p k(conj J A))b len C)].
destruct C as[Src|(h1&q&H1&Nq&Rq&S)].
+pose proof(proj1(Peers hp r st Ptr Ret Named Size Live)b len Src);lia.
+assert(h1=hp)by(unfold Yn in Ptr,H1;rewrite Ptr in H1;now injection H1);subst h1.
destruct(Prot hp os fs q Ptr Bl Tr(fun v I=>proj1(proj1 G v I))Nq Rq)as(L&_).
pose proof(ready_segments_above s hp q Rq b len S);lia.
- intros h ix H N R p k J A;exact(proj2(Gap p k(conj J A))h ix H N R).
Qed.
End QbpM.
Module QbpN.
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
Import QbNa QT Qca Qav QbF8 QCJ Qcf QgJ QTR Ql1 Q6S Qaq QJ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).
Definition Yh1O:=Eval vm_compute in grow_preparation 20(source_callees getter).
Definition getter_member:=Ydz Yh1O.
Definition Yh1P:=Eval vm_compute in grow_preparation 20(List.filter(fun f=>negb(bool_decide(f=strlit "get_pre_tx_storage")))(callees(Yh guestFn_idx_start_storage))).
Definition Yh1Q:=Ydz Yh1P.
Example scan_scope_checks:forallb(YaD world_mark getter_member)(functions guestAst)=true/\ forallb(YaD(fun _=>false)getter_member)(functions guestAst)=true/\ excludes_site(fun _=>false)getter_member getter=true/\ forallb(YaD world_mark Yh1Q)(functions guestAst)=true/\ forallb(fun f=>bool_decide(f=strlit "get_pre_tx_storage")||Yh1Q f)(callees(Yh guestFn_idx_start_storage))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh1R {F}(h y:state 64 F):code h=Yi ->reached(Yh guestFn_idx_start_storage)h Ycy y ->exists site x args ls rt,lreach(Yh guestFn_idx_start_storage)h site x/\ YJ site(strlit "get_pre_tx_storage")args/\ QJ.entry_call x(strlit "get_pre_tx_storage")args getter ls rt/\ lreach getter(set_locals ls(dec_clock x))Ycy y.
Proof.
intros C At.
destruct scan_scope_checks as(M&G&B&Outside&All).
destruct(YfVk _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(Yjh _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Ydb _ _ _ _ C L)as Cx.
pose proof(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YMt _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(YeI _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaR _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
End QbpN.
Module QbpO.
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
Import QbpN QeS QT QU Qca QCJ QgJ QHT Qkm Q6S Qaq QJ Qab Qbj QjJ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).
Import extra.
Theorem Yh1S {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->lreach getter s Ycy y ->exists en fin rv,Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj y=Yj fin.
Proof.
intros C Key L.
assert(Here:YJ Ycy(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[Yh guestFn_get_pre_tx_storage body]in L.
apply Yfy in L;destruct L as[[E0 _]|(b&ls&rt&v&mid&En&Get&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
pose proof(Ydzr(set_locals ls(dec_clock s))mid v C Get)as Frame.
set(after:=set_var(strlit "v")v(set_locals(locals s)mid))in L.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
apply YdW in L;destruct L as[[E0 _]|[L|(u&Test&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval after _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval after _)as[x|]in Test;try discriminate Test;destruct(_<=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as<-.
apply YdW in L;destruct L as[[E0 _]|[L|(before&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity. }
apply Yfy in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
2:{ exfalso;eapply Yjh;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(Ydh after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,fin,rv end.
exact(conj Frame(conj eq_refl(conj Body Exit))).
Qed.
Example scan_getter_sites:forallb(fun p=>negb(YNX(strlit "get_pre_tx_storage")p)||bool_decide(p=Yq7 true))(subs index_body)=true.
Proof. vm_compute;first[reflexivity|match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end]. Qed.
Theorem Yh1T {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s Ycy y ->exists x en fin rv,lreach index_body s(Yq7 true)x/\ Yj en=Yj x/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj y=Yj fin.
Proof.
intros C Key At.
destruct(Yh1R s y C At)as(site&x&args&ls&rt&L&Call&En&Inside).
pose proof(Ydb _ _ _ _ C L)as Cx.
pose proof(proj1(forallb_forall _ _)scan_getter_sites site(Qca.lreach_sub _ _ _ _ L))as Site.
apply orb_true_iff in Site as[Bad|Site].
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[->_];discriminate Bad. }
apply bool_decide_spec in Site;subst site.
destruct Call as[_<-].
assert(A:Ya x(strlit "addr")addr).
{ unfold Ya;rewrite(YjI(strlit "addr")index_body s(Yq7 true)x ltac:(vm_compute;reflexivity)L);exact Key. }
destruct En as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cx,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists x;lazymatch type of Inside with lreach _ ?st _ _=>destruct(Yh1S st y addr Cx eq_refl Inside)as(en&fin&rv&Rest)end.
exists en,fin,rv;exact(conj L Rest).
Qed.
End QbpO.
Module QbpP.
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
Import QaD QcD QbpO Qas QT Qag QU Qb3 Qboq QQ QHT Qac Q6S QJ Qab Q5t QfO Qau SiteTracker Qo3 QbOU Qcr.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
  Theorem Yh1U {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped s ->Ya s(strlit "addr")addr ->sourceBase<=w2n ws -> (forall x,lreach index_body s(Yq7 true)x ->Tables x/\Ynr x tx addr/\YbY x bs ws item) ->reached index_body s Ycy y ->YbY y bs ws item/\Tables y.
Proof.
intros owns Tables M Key Low Pre At.
destruct(Yh1T s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
destruct(Pre x L)as(Tx&Ix&Cache).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ L))as Mx.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mx).
pose proof(YrY x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Tx)as Te.
destruct(Yh0O x en tx addr Entry Ix)as(aw&Cell&Index).
destruct(YfyS en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te Addr Cell Index Run)as(Done&Keep).
split;[|exact(YrY fin y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)].
change(YbY(Yj y)bs ws item);rewrite Exit;change(YbY fin bs ws item).
assert(C:YbY en bs ws item)by(change(YbY(Yj en)bs ws item);rewrite Entry;exact Cache).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yjd en fin bs bs ws item C(N.le_refl _)_ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,en)(proj1 Me)eq_refl _ _ Run).
- intros b len a Seg W.
destruct(Yl7 en bs ws item Low C b len Seg)as(H&_&End).
apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;do 5 right;auto.
+unfold YD in*;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbpP.
Module QbpQ.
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
Import Q3o Qev QT QU QCJ QgJ Qvg QQ QHT Qkm Qaq Qab QjJ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Theorem Yh1V {F}(s x:state 64 F)buf(P:state 64 F->Prop):mapped s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall a b,Yj b=Yj a ->P a ->P b) -> (forall p a b,YvZ p ->mapped a ->Ya a(strlit "kb")buf ->evaluate(p,a)=(None,b) ->P a ->locals b=locals a/\P b) ->P s ->lreach index_body s(Yq7 true)x ->P x.
Proof.
intros M KB Frame Step Init L.
assert(Here:YJ(Yq7 true)(strlit "get_pre_tx_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[Yh guestFn_idx_start_storage body]in L.
apply Ymr in L;destruct L as[[E _]|(v&Read&_&L)];[discriminate E|].
change(FLOOKUP(globals s)Ybm=Some v)in Read;rewrite KB in Read;injection Read as<-.
set(cur:=set_var(strlit "kb")(ValWord buf)s)in L.
assert(K:Ya cur(strlit "kb")buf)by(unfold cur,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:P cur)by exact(Frame s cur eq_refl Init).
assert(Mc:mapped cur)by exact M.
do 3(apply YdW in L;destruct L as[[E _]|[L|(next&Run&L)]]; [discriminate E|exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity|];lazymatch type of Run with evaluate(?p,_)=_=>destruct(Step p cur next ltac:(unfold YvZ;auto 6)Mc K Run R)as(Loc&R')end;assert(K':Ya next(strlit "kb")buf)by(unfold Ya;rewrite Loc;exact K);pose proof(YI _ _ _ _ Run Mc)as M';clear Mc K R Loc Run;clear cur;rename next into cur,R' into R,K' into K,M' into Mc).
apply Yfy in L;destruct L as[[E _]|(b&ls&rt&val&mid&En&Get&_&_&L)].
{ rewrite E in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mc)En D)as ->.
pose proof(Ysl(set_locals ls(dec_clock cur))mid val(proj1 Mc)Get)as Eq.
apply YdW in L;destruct L as[[E _]|[L|(before&Test&L)]].
{ discriminate E. }
{ exfalso;eapply Yjh;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval _ _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval _ _)as[z|]in Test;try discriminate Test;destruct(_<=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as<-.
apply Yfy in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
- apply(Frame cur);[exact Eq|exact R].
- exfalso;eapply Yjh;[|exact Last|exact Here];vm_compute;reflexivity.
Qed.
End QbpQ.
Module QbpR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qbm Qb4V Q0I Qb5 Qas Qmu QeX Q78 Qdq QZ QT QU Qb3 Qaa Qc2 QQ Qb4T QBC QbO QcF Qb4W Qlq QqA QaJ Qau Qat QhP QaT Qae Qa9 QbE Qa0 QcC Qb4U.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yh1W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop)(pieces:word 64->N->Prop)(avoid:table_instance->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcP parts records zones p k) /\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->avoid ix) ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yd2 t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcP parts records zones p k) /\ forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)) ->YaB t hp ix ->avoid ix) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yepr s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BaseCover M(YdV s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Bin D Operand Dst Key Value Run)as(Tz&Protected).
pose proof(proj1 Tz)as FinalRuntime.
pose proof(Yepp s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybl s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(YenF s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yepi s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YYc t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as(Shield&Clear);split.
- intros c k S;destruct(Shield c k S)as((p&size&Cover&L&R) &Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
- intros q N R;rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto)),IndexName in N.
injection N as E.
assert(index=q)by(exact(Yba t top top index q(YaQ t top index Ix)(YaQ t top q R)E)).
subst q;exact(Clear index IndexName IndexReady). }
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
Qed.
End QbpR.
Module QbpS.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdO Qbm Qb5 Qld QeX Qw6 Qdq QZ QeB Qaa QQ QcF Qlq QqA Qpl QWs Qbh QaR Qau Qat Qae Qa9 QbE Qa0 QcC.
Open Scope N_scope.
  Theorem Yh1X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(pieces:word 64->N->Prop)(avoid:table_instance->Prop):mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcP parts records zones p k) /\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->avoid ix) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->owns buf 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcP parts records zones p k) /\ forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)) ->YaB t hp ix ->avoid ix).
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &Shield&Clear) &IX)Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(WordFrame:forall b n a,YU b n buf 64 ->YD b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)buf 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcP parts records zones buf 64)by exact Buf.
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YDN s hp dir parts records zones buf 64 C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia. }
assert(HeatT:YC0 t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- split;[exact(conj Packet HeatT)|split;[exact Shield|]].
intros q N R;rewrite G,Name in N;injection N as E.
assert(index=q)by(exact(Yba t hp hp index q(YaQ t hp index Ix)(YaQ t hp q R)E)).
subst q;exact(Clear index Name Ready).
Qed.
End QbpS.
Module QbpT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qml QcD QbpK Qbm QbpR Q0I Qb5 Qas QeX QT Q9Y Qb3 QKz QQ Qlq QkM Qau Qat QaT Qae.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QbpS QbO Qaa.
Theorem Yh1Y {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:mapped s ->Yh1H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n ws+40<=w2n bs ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yh1H t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M((kb&Prefix) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Far) &Last)Early Late Ws Gl Dom Byte Words.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(cache:=YnU ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>YV item p k/\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,YV ix b len ->YU b len p k).
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,pieces p k ->YcP ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->avoid ix)).
{ split;[exact(YrV s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k(J&L);exact(proj1(Far p k J L)).
- intros ix N R p k(J&L);exact(proj2(Far p k J L)ix N R). }
assert(Buf:both buf 64).
{ left;left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh1X s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
split.
- exists kb;destruct Prefix as((h&Ptr&A&Lim&Low&C) &Clear&Gap&_).
refine(YRo t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap(Yen t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
exists h;refine(conj _(conj A(conj Lim(conj Low _)))).
+unfold Yn;now rewrite Gl.
+refine(Yjd s t h h ws item C(N.le_refl _)ltac:(now rewrite Gl)Dom Byte _).
pose proof Runtime as(_&_&_&_&_&_&_&_&TF&FM&_).
intros b len a[(-> & ->)|Seg] [StartA EndA];apply Words;[left;lia|].
specialize(Loc b len Seg);lia.
- split;[exact Loc|split;[exact(Yen t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h&ps&rs&zs&os&fs&ix&P&Cd0&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&Clear) &End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End QbpT.
Module QbpU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qml QcD QbpK Qbm QbpR Q0I Qb5 Qas QeX QZ QT Qag Q9Y QU Qb3 QKz QQ Qlq QkM Qau Qat QsA Qo3 QaT Qae.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yh1Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item tab aw key ret:mapped s ->Yh1H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->Yl s bs 72=Word tab ->Yl s tx 32=Word aw ->YiB s aw key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yh1H t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M((kb&Prefix) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Far) &Last)D S I Tk K V Run.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(cache:=YnU ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>YV item p k/\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,YV ix b len ->YU b len p k).
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,pieces p k ->YcP ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->avoid ix)).
{ split;[exact(YrV s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k(J&L);exact(proj1(Far p k J L)).
- intros ix N R p k(J&L);exact(proj2(Far p k J L)ix N R). }
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YenE s tx YaL both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh1W s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL tab key(n2w 1)ret both pieces avoid(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
- exists kb;destruct Prefix as((h&Ptr&A&Lim&Low&C) &Clear&Gap&_).
refine(YRo t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap(Yen t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
destruct(YqA s t h ret M Ptr A Lim Run)as(_&top&Pt&_&Grow&Cap).
pose proof Rt as(h0&_&_&_&P&Al&_).
assert(h0=top)by(unfold Yn in P,Pt;rewrite Pt in P;now injection P);subst h0.
exists top;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yjd s t h top ws item C Grow _ Dom Byte _).
+exact(Yao _ _(proj1 decoder_keeps_ws)(setter,s)(proj1 M)eq_refl _ _ Run).
+intros b len a Reg WordAt;exact(Keep b len a(or_intror(or_intror Reg))WordAt).
- split;[exact Loc|split;[exact(Yen t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h&ps&rs&zs&os&fs&ix&P&Cd0&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&Clear) &End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End QbpU.
Module QbpV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QbpJ QbOf Qb5 Qas QeH QeX QeB Qb3 QcF Qlq QkM QqA Qbh Qau Qat QlC QayT Qae QcC.
Open Scope N_scope.
Import alignment.
Definition Yh1a(msg:word 64)st item p k:=YV st p k \/ (YV item p k/\w2n msg+176<=w2n p).
Definition Yh1b {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh1a msg st item in let both:=fun b len=>owns b len \/Y b len in FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) /\Yaw st=60/\ (forall h,Yn s h ->YaB s h st) /\ YlC pl bs msg item/\Yau(YV st)item/\ (forall p k,Y p k ->w2n arr+128<=w2n p/\YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k) /\ Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,Y p k ->YcP ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->Yau Y ix).
Theorem Yh1c {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>Yz7 s h buf X/\Yau X item/\Yau(YV st)item).
Proof.
intros L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Yh1a msg st item).
pose proof(Yen s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh1C s h bs tx msg pl bo owns dir parts records zones ix).
assert(Disjoint:forall b len p k,X b len ->Y p k ->YU b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YDN s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(Yif s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yif s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yif s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Yba s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Ywb s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(ready_segments_above s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcE s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
End QbpV.
Module QbpW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QbpV QbpS Qbm QbpR Q0I Qas QZ QT Qag QU Qb3 Qaa QKz QQ QbO Qau Qat QsA QayR QaT Qae Qa9.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yh1d {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:mapped s ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yh1b t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros M(Named&Size&Live&Loc&Gap&Order&Both)Early Late Gl Dom Byte Words.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(pieces:=Yh1a msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yau pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh1X s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yn in H;rewrite Gl in H.
destruct(Live h H)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
refine(Ygu s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(or_introl J))as(_&_&_&Of);unfold YU in Of;lia.
Qed.
  Definition scan_words {F}(s t:state 64 F)(bs msg:word 64)item:=memaddrs t=memaddrs s/\be t=be s/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\ (forall b len a,YV item b len ->w2n msg+176<=w2n b ->YD b len a ->memory t a=memory s a) /\ forall h top,Yn s h ->Yn t top ->w2n h<=w2n top.
Lemma scan_words_trans {F}(s t u:state 64 F)bs msg item: (exists h,Yn t h) ->scan_words s t bs msg item ->scan_words t u bs msg item ->scan_words s u bs msg item.
Proof.
intros(h&Ptr)(D&B&L&A&G)(D' &B' &L' &A' &G').
split;[now rewrite D'|split;[now rewrite B'|split;[|split]]].
- intros a I J;rewrite(L' a I J);exact(L a I J).
- intros b len a I J C;rewrite(A' b len a I J C);exact(A b len a I J C).
- intros x y P Q;exact(N.le_trans _ _ _(G x h P Ptr)(G' h y Ptr Q)).
Qed.
Lemma Yh1e {F}(s t:state 64 F)(bs msg buf:word 64)item:w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->scan_words s t bs msg item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a _ L C;apply Keep;unfold YD in C;lia.
- intros h top P Q;unfold Yn in*;rewrite G,P in Q;now injection Q as<-.
Qed.
Theorem Yh1f {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret:mapped s ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yl s bs 72=Word tab ->Yl s tx 32=Word aw ->YiB s aw key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yh1b t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\ scan_words s t bs msg item.
Proof.
intros M(Named&Size&Live&Loc&Gap&Order&Both)D S I Tk K V Run.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(pieces:=Yh1a msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yau pieces).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YenE s tx YaL both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh1W s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL tab key(n2w 1)ret both pieces avoid(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(conj Dom(conj Byte(conj _(conj _ _)))).
- intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;do 5 right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(or_intror(conj J H)))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0&_&_&_&Ptr&A&Lim&_).
assert(h0=h)by(unfold Yn in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(YqA s t h ret M P A Lim Run)as(_&u&Pu&_&Grow&_).
unfold Yn in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as<-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yao _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h&_&_&_&Ptr&A&Lim&_).
destruct(YqA s t h ret M Ptr A Lim Run)as(_&h0&P&_&Grow&Cap).
assert(h0=top)by(unfold Yn in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ygu s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(or_introl J))WordAt).
Qed.
End QbpW.
Module QbpX.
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
Import QbpO QzS QT Qca Qav QCJ Qcf QcT QgJ QTR QHT Ql1 QJ Qab QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).
Definition Yh1g(p:prog 64):=match p with|DecCall k _ f[panLang.Const w]_=>bool_decide(k=strlit "rec" /\f=strlit "alloc" /\w=n2w 32) |_=>false end.
Definition Yh1h:=Eval vm_compute in grow_preparation 20(source_callees index_body).
Definition Yh1i:=Ydz Yh1h.
Example scan_allocation_checks:forallb(YaD Yh1g Yh1i)(functions guestAst)=true/\ forallb(YaD(fun _=>false)Yh1i)(functions guestAst)=true/\ excludes_site(fun _=>false)Yh1i index_body=true/\ forallb(fun p=>negb(YjT Yh1g p)||YNX(strlit "get_pre_tx_storage")p)(subs index_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma lexical_parent {F} root(s:state 64 F)q y mark:lreach root s q y ->mark q=true ->mark root=false ->exists site x,lreach root s site x/\lchild site x q y/\YjT mark site=true.
Proof.
intros L A B;inversion L as[|p x q0 y0 At Edge];subst;[congruence|].
exists p,x;split;[exact At|split;[exact Edge|]].
destruct Edge;cbn[YjT];try exact A;try solve[rewrite A;reflexivity|rewrite A;apply orb_true_r].
destruct(negb _)in A;rewrite A;[reflexivity|apply orb_true_r].
Qed.
Import Qaf QU QeS Q6S.
Import extra.
Local Opaque guestAst Yi evaluate.
Theorem Yh1j {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s(YhT true)y ->exists x g z v,lreach index_body s(Yq7 true)x/\ reached index_body s getter g/\Yj g=Yj x/\ evaluate(getter,g)=(Some(panSem.Return v),z) /\Yj y=Yj z/\Ya g(strlit "addr")addr.
Proof.
intros C Key At.
destruct scan_allocation_checks as(Closed&All&Root&Sites).
pose proof(YMt _ _ _ _ _ _ Closed All Root C At eq_refl)as L.
destruct(lexical_parent _ _ _ _ Yh1g L eq_refl eq_refl)as(p&x&Px&Step&Parent).
pose proof(Qca.lreach_sub _ _ _ _ Px)as I.
pose proof(proj1(forallb_forall _ _)Sites p I)as Check.
cbv beta in Check;rewrite Parent in Check.
pose proof(proj1(forallb_forall _ _)scan_getter_sites p I)as Site.
change(YNX(strlit "get_pre_tx_storage")p=true)in Check.
cbv beta in Site;rewrite Check in Site;cbn[negb orb]in Site;apply bool_decide_spec in Site;subst p.
unfold Yq7 in Step;cbn[Ye5a]in Step.
inversion Step as[| | | | | | |k sh f args q s0 bd ls rt val u En Run];subst.
assert(D:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(Ydb _ _ _ _ C Px)En D)as ->.
exists x,(set_locals ls(dec_clock x)),u,val;split;[exact Px|split].
{ eapply reached_child;[exact(Y8 _ _ _ _ Px)|eapply bound_run;exact En]. }
refine(conj eq_refl(conj Run(conj eq_refl _))).
pose proof(Ydb _ _ _ _ C Px)as Cx.
assert(A:Ya x(strlit "addr")addr).
{ unfold Ya;rewrite(YjI(strlit "addr")index_body s(Yq7 true)x ltac:(vm_compute;reflexivity)Px);exact Key. }
destruct En as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cx,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem Yh1k {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s(YhT true)y ->exists x,lreach index_body s(Yq7 true)x/\ (Yj y=Yj x \/exists en fin before last rv v,Yj en=Yj x/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\reached index_body s Ycy before/\ evaluate(Ycy,before)=(Some(panSem.Return v),last) /\Yj y=Yj last).
Proof.
intros C Key At.
destruct(Yh1j s y addr C Key At)as(x&g&z&v&L&Hit&E&Run&Exit&Arg).
exists x;split;[exact L|].
destruct(Ydzs _ s g z addr v Hit(YN _ _ C _ _ Hit)Arg Run)as[Frame|(en&fin&before&last&rv&_&Entry&K&Mark&Back&_&Site&Suf&End)].
- left;exact(eq_trans Exit(eq_trans Frame E)).
- right;exists en,fin,before,last,rv,v.
exact(conj(eq_trans Entry E)(conj K(conj Mark(conj Back(conj Site(conj Suf(eq_trans Exit End))))))).
Qed.
End QbpX.
Module QbpY.
Import Qae.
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
Import QaD QbpO Qas QT QU Qb3 Qboq QQ Q6S QJ Qab SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import QbpP QbpQ Q3o Qev QbO Qaa ProtectedGlobal.
Import Qrz QbE Qbm QZ Qat QbpW QbpV QbpX QzS QkM QaR.
Theorem Yh1l {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reserve:=fun u=>Yh1b u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in let Cache:=fun u=>Reserve u/\scan_words s u bs msg item in mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ynr s tx addr ->Reserve s ->reached index_body s(YhT true)y ->Cache y \/exists before last v,reached index_body s Ycy before/\Cache before/\ evaluate(Ycy,before)=(Some(panSem.Return v),last) /\Yj y=Yj last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yn u h).
{ intros u(_&_&_&_&_&_&_&h&_&_&_&_&_&_&H&_);eauto. }
assert(High:w2n buf+64<=w2n msg).
{ destruct R0 as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
assert(C:Cache s).
{ split;[exact R0|exact(Yh1e s s bs msg buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a -> (forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra&Wa)G D B W;split.
- exact(Yh1d a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Ma Ra Before After G D B W).
- exact(scan_words_trans s a b bs msg item(Ptr a Ra)Wa(Yh1e a b bs msg buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yj b=Yj a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E) (fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh1k s y addr(proj1 M)Key At)as(x&L&Cases).
assert(Base:forall u,Cache u ->Y7 u bs tx msg fence first owns).
{ intros u((_&_&_&_&_&_&R&_) &_).
exact(Yen u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u/\Ynr u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh1V s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(Yh0O a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yj b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YKo a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh0P a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YI _ _ _ _ Ev Ma)(conj Ib(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
destruct Cases as[E|(en&fin&before&last&rv&v&Entry&Addr&Run&Exit&At0&Ev&E)].
{ left;exact(Frame x y Mx E Cached). }
right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin before(YI _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv en bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 en fin bs(Yo q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Eu;exact Me).
apply(Frame z fin(YI _ _ _ _ Body Mu)Ez).
destruct(Yh0O x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yl u bs 72=Word(Yo q))by(change(Yl(Yj u)bs 72=Word(Yo q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru&Wu).
destruct(Yh1f u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yo q)aw addr ret Mu Ru D Cell Index T K V Body)as(Rz&Wz).
exact(conj Rz(scan_words_trans s u z bs msg item(Ptr u Ru)Wu Wz)).
Qed.
End QbpY.
Module QbpZ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb5 Qas QT Qb3 QQ QcF QTp QMF Qb5w Qau Qat QlC Qae Qa9 QcC Qad.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import alignment.
Definition Yh1m {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)(wanted:word 64->Prop)(X:word 64->N->Prop):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 s hp buf X/\Yj7 s bs tx msg owns X/\ YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a).
Theorem Yh1n {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yh1m s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YD b n a ->memory t a=memory s a) -> (forall st,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp st ->forall b n a,YV st b n ->YD b n a ->memory t a=memory s a) ->Yh1m t top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns M H P Al Span(Bounds&Gap& (st&Named&Size&Live&Sep) &Cover&Dc&Ic&Wc)G Dom Byte Keep StKeep.
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&R)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ R(proj1 Span)W eq_refl Dom Byte Kept). }
split;[intros b k B;pose proof(Bounds b k B);lia|split;[exact Gap|split]].
- exists st;split;[rewrite G by(cbn;tauto);exact Named|exact(conj Size(conj(Move st Live(StKeep st Named Live))Sep))].
- split;[|split].
+refine(YeuO s t bs tx msg fence first hp top owns X(proj1 Dc)H(proj1 Span)Dom Byte Cover _).
intros os fs ws B T W Gr a Cell;destruct(Cover hp os fs ws H B T W Gr a Cell)as(b&k&J&WordAt);exact(Keep b k a J WordAt).
+exact(YexK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dc H P Al Span Cover Ic(fun k I=>G k ltac:(cbn in I|-*;tauto))Dom Byte Keep).
+split;[|exact Wc].
destruct Dc as(_&h&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&Name&_&_&Ready&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros q N R;rewrite G,Name in N by(cbn;tauto);injection N as E.
pose proof(Move ix Ready(fun b k a J=>Keep b k a(Ic ix Name Ready b k J)))as Rt.
assert(ix=q)by(exact(Yba t top top ix q(YaQ t top ix Rt)(YaQ t top q R)E)).
subst q;exact(Ic ix Name Ready).
Qed.
End QbpZ.
Module Qbpa.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QbpZ Qb5 QzS Qas Qci QT Qag Qaw Qb3 Qan Qah QhB QQ Qc1 Qac Qai Q6S Qaq QJ Qab Qcw QY Qau Qat QG QarI Qb9y QasV Qae Qad.
Open Scope N_scope.
Local Abbreviation YhH:=(YhT true).
Import panLang.
Definition Yh1o {F}(s:state 64 F)hp(X:word 64->N->Prop)b len:=X b len \/exists st,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) /\ YaB s hp st/\YV st b len.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycy) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh1p input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->Yh1m s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X -> (forall b n,Yh1o s hp X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->YFT s(Yh1o s hp X) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall y top,Yj y=Yj t ->Yn y top ->Yh1m y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yaa _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,Yh1o s hp X b n ->YD b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower(Yh1o s hp X)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(Yn(Yj y)endp)in Heap;rewrite Exit in Heap;change(Yn t endp)in Heap.
unfold Yn in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(Yh1n s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal(@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal(@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End Qbpa.
Module Qbpb.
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
Import QaD QbpO Qas QT QU Qb3 Qboq QQ Q6S QJ Qab SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import QbpP QbpQ Q3o Qev QbO Qaa ProtectedGlobal.
Import QbpT QbpU QbpK Qrz QbE Qbm QZ Qat.
Theorem Yh1q {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Cache:=fun u=>Yh1H u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item in mapped s ->Ya s(strlit "addr")addr ->w2n ws+40<=w2n bs ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ynr s tx addr ->Cache s ->reached index_body s Ycy y ->Cache y.
Proof.
intros owns Cache M Key Low KB Before After Ix C At.
assert(Frame:forall a b,mapped a ->Yj b=Yj a ->Cache a ->Cache b).
{ intros a b Ma E Ca.
exact(Yh1Y a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E) (fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh1T s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
pose(P:=fun u=>mapped u/\Ynr u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh1V s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(Yh0O a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yj b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YKo a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh0P a b bs tx msg fence first owns buf addr(proj1(proj2(proj2 Ca)))Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YI _ _ _ _ Ev Ma)(conj Ib(Yh1Y a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YI _ _ _ _ Run Me)Exit).
pose proof(proj1(proj2(proj2 Ce)))as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv en bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 en fin bs(Yo q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Eu;exact Me).
apply(Frame z fin(YI _ _ _ _ Body Mu)Ez).
destruct(Yh0O x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yl u bs 72=Word(Yo q))by(change(Yl(Yj u)bs 72=Word(Yo q));rewrite Eu;exact(proj2 Slot)).
exact(Yh1Z u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item(Yo q)aw addr ret Mu(Frame en u Me Eu Ce)D Cell Index T K V Body).
Qed.
End Qbpb.
Module Qbpc.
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
Import QaD QcD QbpO Qas QT QU Qb3 Qboq QQ Q6S QJ Qab Q5t QfO Qau SiteTracker Qcr.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import QbpP QbpQ Q3o Qev QbO Qaa ProtectedGlobal Qb83.
Theorem Yh1r {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped s ->Ya s(strlit "addr")addr ->sourceBase<=w2n ws ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->Ynr s tx addr ->YbY s bs ws item ->reached index_body s Ycy y ->YbY y bs ws item/\Tables y.
Proof.
intros owns Tables M Key Low KB Before After Ts Ix C.
apply(Yh1U s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item M Key Low).
intros x L.
pose(P:=fun u=>Tables u/\Ynr u tx addr/\YbY u bs ws item).
refine(Yh1V s x buf P M KB _ _(conj Ts(conj Ix C))L).
- intros a b E(Ta&Ia&Ca).
refine(conj(YrY a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Ta)(conj(Yh0O a b tx addr E Ia)_)).
change(YbY(Yj b)bs ws item);rewrite E;exact Ca.
- intros p a b Piece Ma K Ev(Ta&Ia&Ca).
destruct(YKo a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Before After Ta Ev)as(Tb&_&_).
assert(Buf:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh0P a b bs tx msg fence first owns buf addr(proj1 Ta)Buf After Ia D Words)as Ib.
refine(conj Loc(conj Tb(conj Ib(Yjd a b bs bs ws item Ca(N.le_refl _)_ D B _)))).
+refine(ProtectedGlobal.globals_check_sound(strlit "ws")_(Yuj _ 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+intros c len z Seg W;apply Words;destruct(Yl7 a bs ws item Low Ca c len Seg)as(_&_&End).
unfold YD in W;left;lia.
Qed.
End Qbpc.
Module Qbpd.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD Qas Qbi QaJ Qau Qat.
Open Scope N_scope.
Import panLang.
  Definition Yh1s {F}(s:state 64 F)msg(hp:word 64)ix:= (forall p k,YV ix p k ->YU msg 176 p k) /\ forall ws q,List.Forall2(YaU s msg)message_access_rows ws ->List.In q ws ->Ybl s hp q ->Yau(YV q)ix.
End Qbpd.
Module Qbpe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qml Qbpd QbpL QboW QbpV QbOf Qb5 Qas Q9Y Qb3 Qya Qlq QkM QUn QaR Qau Qat Qyq QayT Qae Qa9.
Open Scope N_scope.
Import alignment.
Definition Yh1t {F}(s:state 64 F)msg:=forall h st,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s h st ->Yh1s s msg h st.
Theorem Yh1u {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n bs<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yjp s bs tx buf arr ->Yh1t s msg ->Yh1K s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->exists st,Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns A B T(Base&_& (Pair&_) &_)Prot Warm Route.
set(High:=fun p k=>YV item p k/\w2n msg+176<=w2n p).
assert(Pack:YlC pl bs msg item/\ Y7 s bs tx msg fence first High/\ (forall h st,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s h st ->w2n arr+128<=w2n(Yo st) ->Yau(YV st)item) /\ (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->Yau High ix) /\ Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yh00 s bs dir packet X item)).
{ destruct Route as[(Low&_&_&_&Start&Ready)|( (kb&Prefix) &Loc&Live&Index&Reg)].
- destruct Base as(Runtime&h&ps&rs&zs&os&fs&ix&P&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Extra) &Last).
assert(Loc:forall p k,YV item p k ->w2n pl+64<=w2n p/\w2n p+k<=w2n bs).
{ intros p k Seg;pose proof(ready_segments_above s bs item Ready p k Seg).
destruct Ready as(Base&_&Str&C);pose proof(Yh1 s bs _ _ _ _ C Base Str p k Seg);lia. }
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
split;[intros p k J;left;exact(Loc p k J)|split].
+refine(Yen s bs tx msg fence first owns High _ Runtime).
intros p k(J&L);pose proof(Loc p k J);lia.
+split;[|split].
*intros hp st H N S LowSt b len p k I J;pose proof(Loc p k J);pose proof(ready_segments_above s hp st S b len I);right;lia.
*intros hp q H N S p k b len(J&L);pose proof(Loc p k J);lia.
*split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Extra|]]|exact Last].
intros p k J;left;exact(proj2(Loc p k J)).
- split;[exact Loc|split;[|split;[|split;[|exact Reg]]]].
+refine(Yen s bs tx msg fence first _ High _(YG4 s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)).
intros p k(J&_);right;right;exact J.
+intros h st H N S _ b len p k I;apply(Live b len p k);right;exists h,st;auto.
+intros h ix H N R p k b len(J&L)I;pose proof(Index h ix H N R p k J L b len I);unfold YU in*;lia. }
destruct Pack as(Loc&Cache&Gap&Index&Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat& (_&st&Named&Size&Live&Cover) &Far) &Last).
destruct(Prot h os fs st H Bl Tr(fun q I=>proj1(proj1 G q I))Named Live)as(Low&Away&Buf).
destruct(Warm h st H Named Live)as(Msg&Rows).
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
exists st;refine(conj Named(conj Size(conj _(conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact Live.
- intros p k[J|(_&L)];[|unfold YU;lia].
pose proof(ready_segments_above s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+assert(Ext:Y7 s bs tx msg fence first(fun b n=>owns b n \/YV st b n)).
{ refine(Yf1J s bs tx msg fence first owns(YV st)Runtime _ _).
*intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
apply YCx;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx(fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L))))Named Live)as(_&Peers&_).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
*intros b len I;destruct Live as(BaseSt&_&Str&C);pose proof(Yh1 s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;lia]]. }
refine(Yen s bs tx msg fence first _ _ _(YrV s bs tx msg fence first _ High Ext Cache)).
intros b len[I|[I|I]];[left;now left|left;now right|now right].
+exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
*intros p k[J|(J&L)];[exact(Cover p k J)|destruct(Far p k J)as[U|(_&C)];[lia|exact C]].
*intros q N S p k b len[J|J]I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold YU in*;lia.
Qed.
End Qbpe.
Module Qbpf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLd Qb8 QT Qag Qav Qah Qa6 QQ Qac Qai Qdf QJ QbR QY Qat QG Qo3.
Open Scope N_scope.
Local Example Yh1v:keeps_key(strlit "ws")YmX YaM=true/\ keeps_key(strlit "bs")YdE YaM=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Yh1w input ctxt s0 k sys lower p en bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n bs/\Ya1 start ws.
Proof.
intros D start Sys At Cut U P B W.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)as(b&h&w&base&bo&item&Root&To&_&_&Bs&Older&Work& (Ws&_&_&Low&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
pose proof(reached_trans _ _ _ _ _ _ To At)as Path.
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ Code(proj1 Yh1v)Path)),Ws in W.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 Yh1v)Path)),Bs in B.
injection W as<-;injection B as<-.
split;[|exact Work].
specialize(Older(Yo item)88(or_introl(conj eq_refl eq_refl)));lia.
Qed.
End Qbpf.
Module Qbpg.
Import list.
Import pan_commonProps.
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
Import QSw QaD Qbm QZ Qbi QayF Qat QlC Qboi Qa0.
Open Scope N_scope.
Lemma Yh1x {F}(s t:state 64 F)bs tx msg os fs ws q:List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->List.NoDup(map Yo((os++fs)++ws)) ->Ycf(Y8Z s bs tx msg)s t ->List.In q ws ->YRc s t(Yo q).
Proof.
intros Bl Tr Wa ND Peer I a C.
apply(Peer(Yo q)88 a);[|exact C].
left;right;right;right;exists q;split;[reflexivity|split;[reflexivity|split]].
- destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(r&At& ((_&Slot) &_)).
change(Yl s bs 72=Word(Yo r))in Slot.
rewrite Slot;intro E;injection E as E.
rewrite map_app in ND;apply(NoDup_app_disj(map Yo(os++fs))(map Yo ws)ND(Yo r)).
+apply in_map;apply in_or_app;left;eapply List.nth_error_In;exact At.
+rewrite E;apply in_map;exact I.
- left;exists os,fs,ws;split;[exact Bl|split;[exact Tr|split;[exact Wa|apply in_or_app;now right]]].
Qed.
End Qbpg.
Module QF5.
Import list.
Import pan_commonProps.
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
Import QaD Qb5 Qfi QZ Qb3q Qbi QcF QfO QWs Q0l Qbh QaJ QayF QaR QOH Qau Qat QbpC Qyq QboX Qboi QaT Qae.
Open Scope N_scope.
Definition Yh1y {F}(s:state 64 F)msg ix:= (forall p k,YV ix p k ->YU msg 176 p k) /\ forall ws q,List.Forall2(YaU s msg)message_access_rows ws ->List.In q ws ->forall p k,YV ix p k ->YU(Yo q)88 p k.
Lemma Yh1z {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first hp ix owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->88<=w2n bs ->Yjp s bs tx buf arr ->Yru s bs ->Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yh1y s msg ix ->Yau(YuR(Y8Z s bs tx msg)buf)ix.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ac&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest)Low Prot(Pair&_)Hp Named Live(Msg&Warm).
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct(YBr s bs tx msg fence first hp owns Runtime Hp)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
assert(Rd:forall q,List.In q(os++fs) ->Ybl s hp q).
{ intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))). }
destruct(Prot hp os fs ix Hp Bl Tr Rd Named Live)as(_&Away&Buf).
intros b len p k[Peer|Buffer]Seg;[|exact(Buf b len p k Buffer Seg)].
destruct Peer as[Row|(h&q&R&Slot&Piece)].
- destruct(Yh02 s bs tx msg os fs ws ac b len Bl Tr Wa Name Row)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]].
+pose proof(Away(n2w 88)(w2n bs+80-88)p k(or_introl(conj eq_refl eq_refl))Seg)as E.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in E;lia.
+exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
+exact(Msg p k Seg).
+exact(Pair hp ac ix Hp Name Named Ready Live _ _ p k(or_introl(conj eq_refl eq_refl))Seg).
+apply in_app_or in I as[I|I];[apply Away;[right;right;exists q;split;[exact I|left;auto]|exact Seg]|exact(Warm ws q Wa I p k Seg)].
- destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yl s tx 32=Word(Yo src))in Tx.
assert(I:List.In src(os++fs))by(apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Yba s h hp q src R(Rd src I));congruence);subst q.
apply Away;[right;right;exists src;auto|exact Seg].
Qed.
Import QlC Qbpg Qbpd.
Definition YlA {F}(s:state 64 F)msg:=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yh1y s msg ix/\Yh1s s msg hp ix.
Lemma Yh20 {F}(s t:state 64 F)bs tx msg fence first owns buf:Y7 s bs tx msg fence first owns ->YlA s msg ->Yh0y s t buf ->Ycf(Y8Z s bs tx msg)s t -> (forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec)) ->YlA t msg.
Proof.
intros(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&Gr&ND&_)Prev(_&Move)Peer Words hp ix Hp Named Live.
destruct(Move hp ix Hp Named Live)as(h0&old&Ptr&Name&R&Addr&Shift&_).
assert(h0=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
destruct(Prev h old H Name R)as((M&W) &_&Whole).
split;split.
- intros b n Seg;destruct(Yenc t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I b n Seg.
destruct(Yez2 s t msg _ _ _ Wa Bind Words q I)as(v&InV&E);rewrite E.
destruct(Yenc t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(W ws v Wa InV b n Was)|left].
destruct(proj1(proj1 Gr v(in_or_app _ _ _(or_intror InV))))as(L&K&Wide&Rep).
destruct(YcE s h _ _ _ _ Rep L Wide(Yo v)88(or_introl(conj eq_refl eq_refl)))as(_&_&End);lia.
- intros b n Seg;destruct(Yenc t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I Q p k b n J Seg.
destruct(Yez2 s t msg _ _ _ Wa Bind Words q I)as(v&InV&E).
pose proof(proj1(proj1 Gr v(in_or_app _ _ _(or_intror InV))))as V.
assert(q=v)by(exact(YIe s t h hp v q V Q E(Yh1x s t bs tx msg os fs ws v Bl Tr Wa ND Peer InV))).
subst q.
destruct(Yenc t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(Whole ws v Wa InV V p k b n J Was)|left].
destruct V as(L&K&Wide&Rep).
destruct(YcE s h _ _ _ _ Rep L Wide p k J)as(_&_&End);lia.
Qed.
End QF5.
Module Qbph.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QaD QF5 Qb5 QzS Qas QeN QT Qb3 Qan QbpG Qya QasU Qc1 Q6S QJ QbR QfO Qlq QasG QMF QN Qau Qat QG Qayc QlC Qyq QayT QasV Qae Qcr QTp Qbow.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Definition Yh21 {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)(X:word 64->N->Prop)sources:Prop:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in YlA en msg/\ forall hp r,Yn en hp ->Ypu en hp bo bo bs r ->exists ws item, (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) /\ (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) /\ (forall before mid q,reached index_body en Ycy before ->Ypu before mid bo bo bs q ->Yo q=Yo r ->YFT before(YFN bs q)) /\ sourceBase<=w2n ws/\ YbY en hp ws item/\ (w2n ws+40<=w2n bs/\Yh17 en hp bs tx arr buf msg dir packet X(YuN en sources)r item) /\ Ya1 start ws.
Theorem Yh22 {F}(start mid en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in code start=Yi ->reached QG.entry_call start Ybf mid ->reached Ybf mid index_body en ->88<=w2n bs ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yjp en bs tx buf arr ->Yh21 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN en sources).
Proof.
intros owns Code Root Hit Low(Reg&Cov&Sep&Floor)Prot(Warm&Inputs)hp r ix H Ret Name Size Live.
destruct(YeN1 start mid en Code Root Hit)as(caller&addr&slot&_&_&_&A&S&_).
destruct(Inputs hp r H Ret)as(ws&item&Suffix&Alloc&Sites&WsLow&WC& (Before&Safe) &Work).
exists addr,slot,ws,item.
refine(conj A(conj S(conj Suffix(conj Alloc(conj Sites(conj WsLow(conj WC(conj(conj Before Safe)(conj _(conj Work _)))))))))).
- intros b len p w Seg Piece.
pose proof(ready_segments_above en hp ix Live b len Seg).
pose proof(Floor hp ix H Name Live).
destruct Safe as[Bound|(_&_&_&Cover&_)].
+right;specialize(Bound p w Piece);lia.
+exact(Cover b len ltac:(lia)(or_introl(or_intror(ex_intro _ hp(ex_intro _ ix(conj H(conj Name(conj Live Seg)))))))p w Piece).
- exact(Yh1z en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp ix owns(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Low Prot Sep H Name Live(proj1(Warm hp ix H Name Live))).
Qed.
End Qbph.
Module Qbpi.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdO QaD Qb5 Qas QT Qb3 QTp QMF Qau Qat QfA Qae Qa9.
Open Scope N_scope.
Import panLang.
Import QbpJ.
  Definition Yb07(pl:word 64) (lo:N) (p:word 64) (len:N):=lo<=w2n p/\len=24/\w2n p+24<=w2n pl+64.
Lemma Yh23 pl lo r(X:word 64->N->Prop): (forall p k,YV r p k ->w2n pl+64<=w2n p) ->Yau X r ->Yau(fun p k=>X p k \/Yb07 pl lo p k)r.
Proof.
intros Hi Old p k b n[H|H]B;[exact(Old p k b n H B)|].
left;unfold Yb07 in H;pose proof(Hi b n B);lia.
Qed.
Local Lemma extend_reads {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Lemma Yh24 {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P(lo:N) (wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s hp ->Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->88<=lo ->lo<=w2n pl ->w2n bs<=w2n hp -> (forall a,wanted a ->Yf6 pl bo a \/Yb07 pl lo a 24) -> (forall Y,P Y ->P(fun p k=>Y p k \/Yb07 pl lo p k)) ->exists X,P X/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\lo<=w2n b/\YU b len buf 64) /\ Yj7 s bs tx msg owns X/\ YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a).
Proof.
intros owns L A B O K T F0 Hp PropY Base Low Top Widen Extend.
destruct(Yh1G s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P L A B O K T F0 Hp PropY)as(Y&PY&Bounds&Look&RC&Ix&Early).
exists(fun p k=>Y p k \/Yb07 pl lo p k);split;[exact(Extend Y PY)|].
split.
- intros p k[C|C].
+destruct(Bounds p k C)as(H&I&J&D&E);exact(conj H(conj I(conj J(conj(N.le_trans _ _ _ Low D)E)))).
+unfold Yb07 in C;repeat split;try lia;left;lia.
- split.
+intros h os fs ws H R S U G a Rg.
destruct(Look h os fs ws H R S U G a Rg)as(b&k&J&V).
exists b,k;exact(conj(or_introl J)V).
+split;[exact(extend_reads s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y(fun p k=>Y p k \/Yb07 pl lo p k)RC(fun b len C=>or_introl C))|].
split;[intros r N R p k B0;left;exact(Ix r N R p k B0)|].
intros a W;destruct(Widen a W)as[H|H].
*destruct(Early a H)as(b&k&J&V);exists b,k;exact(conj(or_introl J)V).
*exists a,24;split;[right;exact H|unfold YD;lia].
Qed.
End Qbpi.
Module Q3C.
Import QbpM QB8 Qr3 QbpY QbpV QbpZ Qbpa Qa9 Qbpb QbpL Qah Qbpc Qboq Qev QU QQ Qac QbpK Qbpe QbpI Qba Qaz QvS Qbpf.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QaD QF5 Qas QeN QT Qb3 Qan QbpG Qya QasU Qc1 Q6S QJ Qlq QasG Qat QG Qayc QlC Qyq QayT Qae Qcr Qbow.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QY Qbm QbpJ QfA QbOX Qbph QnM QdZ QaU Qai QaR QayF QcF QcC QWs QZ Qae.
Lemma Yh25 {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix fence first mid q:Y7 s bs tx msg fence first owns ->Yn s hp ->Ypu s mid bo bo bs q ->forall b len,YFN bs q b len ->Yh1C s hp bs tx msg pl bo owns dir parts records zones ix b len.
Proof.
intros R H(_& (_&Field) &_&_&_&Ready&_)b len[B|Seg];[left;exact B|].
destruct(YBr s bs tx msg fence first hp owns R H)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(dst&Ar& ((_&Dst) &_)).
change(Yl s bs 72=Word(Yo dst))in Dst.
assert(J:List.In dst((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact Ar).
assert(q=dst)by(apply(Yba s mid hp q dst Ready(proj1(proj1 Gr dst J)));congruence);subst q.
do 7 right;exists os,fs,ws,dst;auto 8.
Qed.
Definition Yh26 {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources:=exists ws item,Yh1M en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Import Qbpi Qd4 Qan.
Definition scan_words {F}(start:state 64 F)pl bo(a:word 64):=Yf6 pl bo a \/ (w2n a+24<=w2n pl+64/\w2n YG<=w2n a/\ forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n a).
Lemma Yh27 {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->Yn s h ->Yh1b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->w2n bs<=w2n h/\ (forall Y,Yz7 s h buf Y/\Yau Y item/\Yau(YV st)item ->Yz7 s h buf(fun p k=>Y p k \/Yb07 pl lo p k) /\ Yau(fun p k=>Y p k \/Yb07 pl lo p k)item/\Yau(YV st)item).
Proof.
intros PL BA H(N&_&S&Loc&_&Order& (hp&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y((q&Name&Size&Ready&Away) &Old&Gap).
assert(st=q)by(apply(Yba s h h st q(YaQ s h st(S h H))(YaQ s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k[[I|I]|I]J.
+exact(Away b len p k(or_introl I)J).
+left;unfold Yb07 in I;pose proof(Order p k(or_introl J));lia.
+exact(Away b len p k(or_intror I)J).
- split;[apply(Yh23 pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem Yh28 input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yc3 en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\Ynr en tx addr) ->Yjp en bs tx buf arr ->Yll en bs bo buf(Yc9 sources) ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X -> (YlA en msg/\Yh26 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources) ->Yh21 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord KeyBound Workspace KB(addr&Key&ArgIx)Prot Peers LoopU(Heads&ws&item&Geometry).
split;[exact Heads|].
intros hp r H Ret.
assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ destruct Geometry as[(_&W&_)|((h0&_&W&_) &_)];exact W. }
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh1w input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YG)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Yh1N en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Yh1u en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st&Res).
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LoopU))as Initial.
assert(Floor:w2n bs<=floor)by lia.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(Yh1L en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Route)as(Entry&Cases).
destruct(Yh1B en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r Workspace Ord KeyBound ltac:(lia)ArrFloor A K H Ret Entry)as(WC&Safe).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->Yf6 pl bo a \/Yb07 pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yb07,low;specialize(Lo nib N);lia]. }
assert(LocAll:forall p k,YV item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Cache:forall u,reached index_body en Ycy u ->exists h,Yn u h/\YbY u h ws item/\ Y4n u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item)).
{ intros u Hit;destruct Cases as[(Early&Cold)|Moved].
- assert(Low:sourceBase<=w2n ws)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
destruct(Yh1r en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key Low KB ltac:(lia)K Initial ArgIx Cold Hit)as(C&Tables).
exact(Yh1J u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor L Early C Tables).
- exact(Yh1I u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor(Yh1q en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key End KB ltac:(lia)K ArgIx Moved Hit)). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj WC(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Cache u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yn in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh24 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh23 pl low item Y LocAll))as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(YjX input ctxt s0 k sys Ycy u D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YEZ input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(Yh1l en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yh27 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh24 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu(Yh1c u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here)LL LP TopLow Wide Widen)as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Cache before Seen)as(top&Ptr&Ready&_).
destruct(Yh27 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh24 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr(Yh1c before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before)LL LP TopLow Wide Widen)as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh1o before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Yba before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(Yh1p input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yh1 before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YEZ input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Cache u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(YEZ input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh25 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Q3C.
Module QqW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QnY Qhe Qzj Q3C QbOf Qb5 Qas QeX QZ QT Qb3 Qaa QbpG Qya QaL QJ QB5 Qlq QaR Qau Qat QvS QlC Qae Qa9 Qcr.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition YhF {F}(s:state 64 F)ws bs pl msg(X:word 64->N->Prop)item:=w2n pl+64<=w2n ws/\Ycm s ws bs/\ Yan s ws 32(Yo item) /\Yaw item=32/\ w2n ws+40<=w2n(Yo item) /\(exists h,YaB s h item) /\ YlC pl bs msg item/\forall b len,YdL msg item b len ->X b len.
Lemma Yh29 {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->YhF s ws bs pl msg X item ->YhF t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yl in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yr7 s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yl;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Ygu s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YD in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Lemma YWp {F}(s:state 64 F)ws bs pl msg X item(top:word 64):YhF s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n bs<=w2n top ->(forall b len,X b len ->w2n b+len<=w2n top) ->YbY s top ws item.
Proof.
intros(_&_&Slot&Size&Older& (h&L&W&Wide&Min&Ak&An&Ao&End&Shape) &Loc&High)Name Fit Bound.
refine(conj Name(conj Slot(conj Size(conj Older(conj L(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj _ Shape)))))))))))).
set(a:=table_arrays_at item).
assert(J:YV item(array_order a)((Yde a+1)*8))by(right;right;right;auto).
destruct(Loc _ _ J)as[(_&E)|A];[exact(N.le_trans _ _ _ E Fit)|exact(Bound _ _(High _ _(conj J A)))].
Qed.
Import SourceSemantics.
Lemma Yh2A {F}(s t:state 64 F)ws bs pl msg tx buf arr owns X item:w2n bs<=w2n arr+128 ->88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->Yc3 s bs tx buf arr msg owns X ->YhF s ws bs pl msg X item ->YhF t ws bs pl msg X item.
Proof.
intros A L D B Keep(_&_&Prefix&_).
refine(Yh29 s t ws bs pl msg X item L D B Keep _).
intros a Start End;apply(Keep _ _ a Prefix);unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Yh2B {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X item h:Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YhF s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yn s h ->YbY s h ws item.
Proof.
intros((Runtime&top&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&registry&regions& ((_&XS&_) &_) &_) &_) &_) &_)Data Name H.
assert(top=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Runtime as(h0&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_).
assert(h0=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst h0.
refine(YWp s ws bs pl msg X item h Data Name ltac:(lia)_).
intros b len I;exact(proj1(proj2(proj2(XS b len I)))).
Qed.
Theorem Yh2C {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YhF s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall p k,YdL msg item p k -> (forall b len,YuN s sources b len ->YU b len p k) /\ forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b len,YV ix b len ->YU b len p k) -> ((exists p k,YdL msg item p k) ->Y7 s bs tx msg fence first(YdL msg item) /\ Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>YlV X s dir packet h ps rs zs/\ forall p k,YdL msg item p k ->YcP ps rs zs p k)) ->Yh26 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Gap More.
pose proof Data as(PW&_&_&_&_&_&Loc&High).
exists ws,item;destruct(classic(exists p k,YdL msg item p k))as[SomeHigh|NoneHigh].
- destruct(More SomeHigh)as(Rt&Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Index&Width&Lo&R&Apart&Scratch&Safe&Floor&Bd&Regions& (Heat&Reg&Protect) &Last).
right;split;[exists h;exact(conj H(Yh2B s ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X item h Loop Data Name H))|].
refine(conj Loc(conj Rt(conj Gap(conj Runtime _)))).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Reg|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_&E)|A];[now left|right].
exact(conj(High p k(conj J A))(Protect p k(conj J A))).
- left;split;[exact PW|].
refine(YWp s ws bs pl msg(fun _ _=>False)item bs _ Name(N.le_refl _)ltac:(intros b k K0;contradiction)).
destruct Data as(_&Placed&Slot&Width&Older&Live&_).
refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Live(conj Loc _))))))).
intros p k J;apply NoneHigh;exists p,k;exact J.
Qed.
Import Qab.
Lemma YQ0 {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->Yj t=Yj s ->YhF s ws bs pl msg X item ->YhF t ws bs pl msg X item.
Proof.
intros Low E;refine(Yh29 s t ws bs pl msg X item Low(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros b len a _ _;exact(f_equal(fun z=>memory z a)E).
- intros a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End QqW.
Module Qbpj.
Import Qef.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB QqW Qzj QzS Q3o Qasc Qev QT Qb7s QU Qvg QaM QQ QHT Qac QJ Qab Qfv QN Qa1 Qau QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YqM:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Definition Yh2D(s t:state 64 F):=memaddrs t=memaddrs s/\be t=be s/\ forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Definition Yh2E(t:state 64 F)rv:=exists u last,reached index_body en(YhT true)u/\Ya u(strlit "kb")buf/\ evaluate(YhT true,u)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\clock t=clock last.
Local Definition complete p:=forall s t rv,reached index_body en p s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Yh2D s t \/Yh2E t rv.
Local Lemma complete_key p q:YvZ p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaG _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct(YKo s u buf p Piece(proj1 Ms)K Fit Put)as(Loc&Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(D&B&Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.
Local Lemma complete_lookup retshape args g e:complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq7 true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ysl(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye5d _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Ye5b true index_body en pre last addr buf rv(proj1 M)Visit ltac:(unfold Ya;rewrite Loc by discriminate;exact A)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)as(g0&mid0&u&z&val0&_&_&_&_&AtU&_&KB&Alloc&Ez&Cz&_).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.
Theorem Yh2F t rv:Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Yh2D en t \/Yh2E t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)Ybm=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yj t=Yj last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q); [|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(D&B&Keep)|(u&z&Au&Ku&Ev&Ez&Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YvZ;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj D(conj B Keep)).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
Lemma Yxv {F}(s:state 64 F)ws bs pl msg X(Y:word 64->N->Prop)item:YhF s ws bs pl msg X item -> (forall b len,YdL msg item b len ->X b len ->Y b len) ->YhF s ws bs pl msg Y item.
Proof.
intros(P&C&S&W&O&R&L&High)Ext.
refine(conj P(conj C(conj S(conj W(conj O(conj R(conj L _))))))).
intros b len J;exact(Ext b len J(High b len J)).
Qed.
Lemma Yh2G {F}(s t:state 64 F)ws bs pl msg X item buf:88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->YhF s ws bs pl msg X item ->Yh2D buf s t ->YhF t ws bs pl msg X item.
Proof.
intros L A B Data(Dom&Byte&Words).
pose proof Data as(_&_&_&_&_&_&_&High).
refine(Yxv t ws bs pl msg(YdL msg item)X item _(fun b len J _=>High b len J)).
refine(Yh29 s t ws bs pl msg _ item L Dom Byte _ _(Yxv s ws bs pl msg X(YdL msg item)item Data(fun b len J _=>J))).
- intros b len a(_&M0)C;apply Words;right;unfold YD in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.
Theorem Yh2H {F}(en t:state 64 F)ws bs pl msg X item addr buf rv:mapped en ->88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->YhF en ws bs pl msg X item ->Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) -> (forall u last,reached index_body en(YhT true)u ->Ya u(strlit "kb")buf ->evaluate(YhT true,u)=(Some(panSem.Return rv),last) ->Yj t=Yj last ->clock t=clock last ->exists next,YhF last ws bs pl msg(Ygb en t X)next) ->exists next,YhF t ws bs pl msg(Ygb en t X)next.
Proof.
intros M L A B Data Addr Key Run Alloc.
destruct(Yh2F en addr buf M ltac:(pose proof(w2n_lt msg);lia)t rv Addr Key Run)as[Scratch|(u&last&At&K&Ev&E&Cl)].
- exists item;exact(Yxv t ws bs pl msg X _ item(Yh2G en t ws bs pl msg X item buf L A B Data Scratch) (fun b len _ J=>or_introl J)).
- destruct(Alloc u last At K Ev E Cl)as(next&New);exists next;exact(YQ0 last t ws bs pl msg _ next L E New).
Qed.
End Qbpj.
Module Qbpk.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqW Qbpj Qab QlC QvS.
Open Scope N_scope.
  Definition Yh2I {F}(mid u:state 64 F)bs pl msg X:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ YhF u ws bs pl msg X item.
Lemma Yh2J {F}(mid u:state 64 F)bs pl msg X(Y:word 64->N->Prop):Yh2I mid u bs pl msg X ->(forall b len,X b len ->Y b len) ->Yh2I mid u bs pl msg Y.
Proof.
intros(L&ws&item&N&D)Ext;split;[exact L|exists ws,item].
exact(conj N(Yxv u ws bs pl msg X Y item D(fun b len _=>Ext b len))).
Qed.
Lemma Yh2K {F}(mid u v:state 64 F)bs pl msg X:Yj v=Yj u ->Yh2I mid u bs pl msg X ->Yh2I mid v bs pl msg X.
Proof.
intros E(L&ws&item&N&D);split;[exact L|exists ws,item].
exact(conj N(YQ0 u v ws bs pl msg X item L E D)).
Qed.
Lemma Yh2L {F}(mid u v:state 64 F)bs pl msg tx buf arr owns X:w2n bs<=w2n arr+128 ->memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Yc3 u bs tx buf arr msg owns X ->Yh2I mid u bs pl msg X ->Yh2I mid v bs pl msg X.
Proof.
intros A D B W Work(L&ws&item&N&Data);split;[exact L|exists ws,item].
exact(conj N(Yh2A u v ws bs pl msg tx buf arr owns X item A L D B W Work Data)).
Qed.
End Qbpk.
Module Qbpl.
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
Import QDG Qat Qa9 Qau Qae QbO Qa0 Qdq QbE QaT Qbm QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Qrz QKz Qab QaT QU.
Import Qb8D QT6 Qpl Qs2 QaJ Qat Qaz QcM QhJ QaD QbO.
  Theorem Yh2M {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret(x:word 64):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YkX s bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->YD(YE bs)(w2n bo-w2n(YE bs))x ->memory t x=memory s x.
Proof.
intros owns M Inv Addr Run Env K88 KBo XGap.
pose proof(proj1 Inv)as(h&os&fs&ws&Hh&_&Hlim&_&_&_&_&_&Bs&_&_&_&_&_&_&Bounds).
pose proof(proj2 Inv)as(hp&segments&records&zones&old&fresh&index&Hp&_&OldRows&_&Grp&ReadyC&_).
assert(Eh:hp=h)by(unfold Yn in Hp,Hh;rewrite Hh in Hp;injection Hp as ->;reflexivity).
subst hp.
pose proof(Env h old OldRows(fun r In=>ReadyC r(List.in_or_app _ _ _(or_introl In))(or_introl In)))as Apart.
destruct(Ybv s bs _ _ YaL OldRows ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&q&post&EqO& (Slot&_)).
assert(InOld:List.In q old)by(rewrite EqO;apply List.in_or_app;right;left;reflexivity).
assert(InAll:List.In q(old++fresh))by(apply List.in_or_app;left;exact InOld).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ready:Ybl en h q).
{ destruct(proj1 Grp q InAll)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Ymt s en h h(Yo q)(Yaw q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(Yj en)cellQ=memory s cellQ);now rewrite Entry. }
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Hh).
assert(OwnBo:owns bo 72)by(left;left;left;unfold YbE,journal_output_regions,YLt;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_&_&BoHp).
pose proof(proj1(YfV _ q)(Apart q InOld)_ _(conj eq_refl eq_refl))as Outside.
change(memory(Yj t)x=memory s x);rewrite Exit;change(memory fin x=memory s x).
rewrite(Ylk en fin h q key(n2w 1)rv Ready He Hlim Me T K V Body(YE bs)(w2n bo-w2n(YE bs))x K88 ltac:(lia)ltac:(lia)Outside XGap).
change(memory(Yj en)x=memory s x);now rewrite Entry.
Qed.
End Qbpl.
Module Qbpm.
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
Import QDG QhP Qat Qa9 Qau Qae Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QLc Qawl QcF QcC QKz Qax3 Qek.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I Qb6m QuJ QhN Qax3 Qaz Qkk Qa9 Qat.
  Theorem Yh2N {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ye3 s bs arr ->owns arr 128 ->w2n(YE bs)<=w2n arr+128 ->mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len x,owns b len ->YD b len x ->memory t x=memory s x) /\Ye3 t bs arr.
Proof.
intros BsO TxO FenceO R0 ArrO KeyArr M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeGA s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybl s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YenF s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeGp s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
assert(BindPost:List.Forall2(YaU t bs)(block_rows++[YaL])(pre++Yd7 target arrays::post)).
{ apply(YYc t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(SepOld:forall m,List.In m old ->forall c k,YV m c k ->YU(YE bs)(Yds(YE bs)arr)c k).
{ intros m Im c k Seg.
destruct(Yeww s s bs _ old os(fun _ _=>eq_refl)Block CatalogB m Im)as(i&Ii&Ai).
assert(Gm:Ybl s hp m).
{ assert(Im3:List.In m(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;left;exact Im).
exact(proj1(proj1 Gr m Im3)). }
assert(Emi:m=i).
{ apply(Yba s hp hp m i Gm(YaQ s hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp os CatalogB(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c k Seg). }
assert(InT:List.In target old)by(rewrite Old;apply in_elt).
destruct(Bounds arr 128 ArrO)as(_&_&ArrHp).
assert(RowsT:Ye3 t bs arr).
{ intros hp' xs BindT ReadyT q Inq c k Seg.
destruct(Yeww t t bs _ xs _(fun _ _=>eq_refl)BindT BindPost q Inq)as(m&Im&Am).
assert(Im2:List.In m(pre++Yd7 target arrays::tail)).
{ apply in_app_or in Im as[Ip|[Ew|Ip]];apply in_or_app;[left;exact Ip|right;left;exact Ew|right;right;unfold tail;apply in_or_app;left;exact Ip]. }
assert(Eqm:q=m).
{ apply(Yba t hp' top q m(YaQ t hp' q(ReadyT q Inq))(proj1(proj1 Group m Im2)));exact(eq_sym Am). }
subst q.
apply in_app_or in Im as[Ip|[Ew|Ip]].
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;left;exact Ip)c k Seg).
- subst m;destruct Origin as[SameA|Above].
+rewrite SameA in Seg;exact(SepOld target InT c k Seg).
+pose proof(proj1(proj1 Group _ ltac:(apply in_elt)))as RN.
destruct RN as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Rn&Ro&_) &Rk&KN&_).
unfold YV,YIi,Yr5 in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
*apply(SepOld target InT);left;split;reflexivity.
*unfold YU,Yds;change(table_arrays_at(Yd7 target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|exact Above].
*unfold YU,Yds;change(table_arrays_at(Yd7 target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(Yd7 target arrays))with arrays in KN,Ro;lia.
*unfold YU,Yds;change(table_arrays_at(Yd7 target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(Yd7 target arrays))with arrays in KN,Ro;lia.
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;right;right;exact Ip)c k Seg). }
split;[|exact(conj W RowsT)].
exists top,(pre++Yd7 target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YYc t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:((pre++Yd7 target arrays::post)++fresh)++warm=pre++Yd7 target arrays::tail)by(unfold tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qbpm.
Module Qbpn.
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
Import QDG Qat Qa9 Qau QbO Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD QLc Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t Qrz QKz Qab QaT QU.
Import Qb88 Q0I Qbpm QuJ Qaz QcM QhJ QaD QbO.
  Theorem Yh2O {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Ye3 s bs arr ->w2n(YE bs)<=w2n arr+128 ->mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len x,owns b len ->YD b len x ->memory t x=memory s x) /\Ye3 t bs arr.
Proof.
intros owns R0 KeyArr M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(Yh2N s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ R0 _ KeyArr M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- left;left;left;unfold YbE,journal_output_regions,YLt;right;right;right;left;left;right;right;split;reflexivity.
- right;exists tr,src;auto.
Qed.
Theorem Yh2P {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ye3 s bs arr ->w2n(YE bs)<=w2n arr+128 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\Ye3 t bs arr.
Proof.
intros owns M Inv Addr Aw Indexed R0 KeyArr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Yeps en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YZg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yh2O en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv(YqR s en bs _ Entry R0)KeyArr Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words&RowsF).
split;[exact(YrY fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
split;[intros b len a O Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell)|].
exact(YqR fin t bs _ Exit RowsF).
Qed.
End Qbpn.
