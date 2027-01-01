From Candidate Require Import ProofBatch0089 ProofBatch0085 ProofBatch0097 ProofBatch0099 ProofBatch0103 ProofBatch0102 ProofBatch0098 ProofBatch0096 ProofBatch0080 ProofBatch0086 ProofBatch0090 ProofBatch0054 ProofBatch0000 ProofBatch0034 ProofBatch0014 ProofBatch0001 ProofBatch0062 ProofBatch0083 ProofBatch0045 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0047 ProofBatch0065 ProofBatch0002 ProofBatch0013 ProofBatch0011 ProofBatch0115 ProofBatch0057 ProofBatch0112 ProofBatch0104 ProofBatch0100 ProofBatch0095 ProofBatch0093 ProofBatch0094 ProofBatch0109 ProofBatch0006 ProofBatch0021 ProofBatch0067 ProofBatch0023 ProofBatch0066 ProofBatch0058 ProofBatch0111 ProofBatch0040 ProofBatch0073 ProofBatch0036 ProofBatch0035 ProofBatch0084 ProofBatch0032 ProofBatch0004 ProofBatch0077 ProofBatch0022 ProofBatch0081 ProofBatch0003 ProofBatch0101 ProofBatch0046 ProofBatch0012 ProofBatch0092 ProofBatch0074 ProofBatch0076 ProofBatch0056 ProofBatch0053 ProofBatch0075 ProofBatch0108 ProofBatch0043 ProofBatch0051 ProofBatch0078 ProofBatch0105 ProofBatch0079 ProofBatch0068 ProofBatch0019 ProofBatch0005 ProofBatch0010 ProofBatch0063 ProofBatch0009 ProofBatch0029 ProofBatch0070 ProofBatch0026 ProofBatch0025 ProofBatch0082 ProofBatch0091 ProofBatch0113 ProofBatch0114 ProofBatch0110 ProofBatch0044 ProofBatch0088 ProofBatch0071 ProofBatch0072 ProofBatch0060 ProofBatch0049 ProofBatch0038 ProofBatch0061 ProofBatch0018 ProofBatch0037 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0020 ProofBatch0059 ProofBatch0030 ProofBatch0069 ProofBatch0041 ProofBatch0106 ProofBatch0107 ProofBatch0064 ProofBatch0087 ProofBatch0008 ProofBatch0017 ProofBatch0031 ProofBatch0033.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.combin Require combin.
From InitE Require Parameters.
Module QcBm.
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
Import QD4 Qju QfZ QQ0 QbmB QblM QTg QbfU QD8 QbZ Qbmo QFa QbOK Q06 Qas QT QU Qan Qvo QaF Qah Qtt Qyf QaE QQ QbF Qba Qai QJ QaU QbR Qab Qaj QY QN Qc5 QG Qaz Qae QcAO QcBE QcAK QcAI QaR QcAH Qc41 Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Yheq tab region input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->YgA s bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Y7 s bs tx msg fence first(band_owns region bs buf) ->YpH s t bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call Outer AboveBuf EndBuf Rt.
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
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Key)as Kg.
destruct(YlJ g bs tx msg fence first ca Kg(proj1(proj2 Tg)))as(Tk&Bk).
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
assert(Mem:memory g=memory s)by exact(f_equal memory E).
destruct(Yhcv input ctxt initial k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Visit)U P Get ltac:(lia) (proj1 Tg)Floor ca Tk Bk Arg(Ya0 s g _ _ _ _ _ E _ Rt) (YyX s g bs tab log buf Outer ltac:(intros q Iq;now rewrite Mem))High ltac:(lia)EndBuf)as(_&Band).
destruct Live as(p&_&_&_&Hp&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold Yn in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
assert(Init:YpH s u bs tab log buf).
{ intros a InBand.
pose proof Outer as(_&_&G1&G2).
assert(Bounds:w2n bs<=w2n a/\w2n a+8<=w2n tx).
{ destruct InBand as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia)ltac:(lia)),(Band a InBand),Mem;reflexivity. }
pose proof(YheB bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb tab M0(reached_trans _ _ _ _ _ _ Site At)Base Span Gap Order High After New K Ru Cu A(or_intror(Yca s u _ _ _ _ _ _ Pass Key))Body(YyX _ _ _ _ _ _ Outer Init)ltac:(lia)AboveBuf EndBuf)as Last.
intros q Iq;rewrite(f_equal memory End:memory t=memory last),(Last q Iq);exact(Init q Iq).
Qed.
End QcBm.
Module QcBn.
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
Import QD4 Qju Qbo2 QfZ QblL QbmA Qvv QbmC Qbfu Qbgn Qbfw Qbmo QFa QbOK QE5 Qas QT Qan Qvo QaF Qah Qyf QaE QQ Qba Qac Qai QJ QbR Qab QY QN Qc5 QG Qaz QbZ QcBl QcBm QcBE QcAK QcAI QaR QcAH Qc41 Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yher tab region input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhz bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->YgA s bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Y7 s bs tx msg fence first(band_owns region bs buf) ->YpH s z bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F)Outer AboveBuf EndBuf Rt.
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
destruct(Ygh0 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&Transfer&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Yguw c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Yca c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
pose proof(YheA bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb tab M0 Sa Base Span Gap Order High After Ta K Ra Ca Done(YyX s a bs tab log buf Outer ltac:(intros q I;now rewrite(f_equal memory A:memory a=memory s)))ltac:(lia)AboveBuf EndBuf)as Clear.
pose proof(Yhep c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk ltac:(lia))as Marked.
assert(Init:YpH s e bs tab log buf).
{ intros q I.
pose proof Outer as(_&_&G1&G2).
assert(Bounds:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(f_equal memory E:memory e=memory v),(Marked q(proj1 Bounds)(proj2 Bounds)), (f_equal memory B:memory c=memory b),(Clear q I),(f_equal memory A:memory a=memory s);reflexivity. }
pose proof(Yheq tab region input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run(YyX _ _ _ _ _ _ Outer Init)AboveBuf EndBuf(Ya0 v e _ _ _ _ _ E _(Pass _(Ya0 b c _ _ _ _ _ B _(proj1(proj2 Transfer _(Ya0 s a _ _ _ _ _ A _ Rt)))))))as Nonce.
intros q I;rewrite(f_equal memory F:memory z=memory f),(Nonce q I);exact(Init q I).
Qed.
End QcBn.
Module QcBo.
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
Import QYN QfZ Qbfu Qbo4 Qbl5 QFa QE5 QbWs QEU Qas QT Qan QaF Qbk QaE Qba Qai QJ Qab QN Qc5 QG Qaz Qae Qbb QcBn QcAK QcAI QaR QcAH Qc41 Qaa Qnc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhes tab region input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yj t=Yj z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->YgA a bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Y7 a bs tx msg fence first(band_owns region bs buf) ->YpH a t bs tab log buf.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
pose proof Rows as Ra;pose proof C as Ca.
destruct(Yk9 a ws bs item(proj1 Ca)Placed)as(Base&Span).
assert(Initial:YpH a en bs tab log buf).
{ pose proof Outer as(_&_&G1&G2).
pose proof Rt as(h0&_&_&_&_&_&Lim0&BT&TF&FM&MF&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros q I;apply Outside.
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YbH _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Yher tab region input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(Yj6 boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace(YyX _ _ _ _ _ _ Outer Initial)AboveBuf EndBuf(Yji a en _ _ _ _ _ _ Rt Dom Byte _ _))as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;lia.
- intros q I;rewrite(f_equal memory End:memory t=memory z),(Result q I);exact(Initial q I).
Qed.
End QcBo.
Module QcBp.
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
Import Qbfb QbgD Qbyy Qbo1 QbzF QGM Qbfu QbmJ Qzv QbWs Qhw Qbk QFc QaU Qaj Qnc Qkc Qbb Qc2k Qc2m QD8 Qbl6 Qau QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT QU Qb1 Qwr Qan QaF Qaa Qap QbJ Qft QaE QaV QQ Qba Qbu Qac Qai Qb4 QJ Qab QY QN Qc5 QG Qaz QcBk QcBo QcAJ QcAK QcAH Qc41.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhet(head:S) (region:word 64->N->Prop) (tab:word 64) (start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->Ygh1 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycp bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Yqc after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaC after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf after ->band_state head bs tx msg fence first region tab log buf y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y).
Theorem Yheu head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YgA head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhen head region tab start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yhet head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Next. unfold Yhet.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step(Rt&Old).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgzF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YghC a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YghW en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgvB input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhJM input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yghp a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:Ytq a z bs tx msg fence first).
{ refine(YrE a en z _ _ _ _ _ _(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(Yji a en bs tx msg fence first X R(YbH _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
+intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr0 len I)as(_&_&Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YD in C0;lia. }
pose proof(Yhes tab region input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step(YyX _ _ _ _ _ _ Outer Old)AboveBuf EndBuf Rt)as TraceBand.
assert(AtZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj(proj1(Rel _ Rt))(YJE _ _ _ _ _ _ _ Old TraceBand)).
destruct(Yggn en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(band_state_frame head z y bs tx msg fence first region tab log buf E AtZ)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(YeG z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(band_state_frame head last y bs tx msg fence first region tab log buf(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfL ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ AtZ).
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
End QcBp.
Module QcBq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlu QCm QfZ Qzv QTg Qbcu Qe5 QbcG QbfU QyT QEb Q9A Qbca Qdl QbZ Qbcv Qbmt Qbgi Qbmo QE5 QEU Qas QT QU Qb1 Qan Qap Qah QaE Qf8 QQ Qba QYW Qai QJ QaU Qab Qaj QY QaR QN Qkc QG Qae Qa7 QcAO QcAN QcAJ QcAK Qc41 Qaz Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yhev head region tab input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycp bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycp bs tx msg fence first u addr/\Live ev rec a u/\band_state head bs tx msg fence first region tab log buf u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run Outer KeyGap LogBuf EndBuf Prior.
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfz g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgZp input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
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
- exact(YgSS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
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
destruct(YgZo s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhE x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycp bs tx msg fence first u addr).
{ apply(YgB z u _ _ _ _ _ addr Keep).
apply(Ymd bs tx msg fence first g z addr Preserve).
exact(YgB x g _ _ _ _ _ addr(Ya0 x g _ _ _ _ _ E)Mode). }
assert(HeldU:band_state head bs tx msg fence first region tab log buf u).
{ destruct(band_state_frame head x g bs tx msg fence first region tab log buf E Prior)as(Rg&Old).
pose proof(YyX _ _ _ _ _ _ Outer Old)as Seed.
enough(Ok:band_state g bs tx msg fence first region tab log buf z).
{ destruct Ok as(Rz0&Band);split;[exact(Keep _ Rz0)|].
destruct Rz0 as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
pose proof Outer as(_&_&G1&G2).
intros q Iq.
assert(Range:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(pose proof(proj1 Order);lia)ltac:(lia)),(Band q Iq);exact(Old q Iq). }
pose proof Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhcs input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhcv input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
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
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QcBq.
Module QcBr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ QblL Qbl5 Qe5 Q9A Qdl QE5 QqS QEU Qas QT QU QaF Qap Qyf QaE QQ Qba QJ QY QN QG Qaz Qc2v QcBE QcAJ QcAK QcAH Qc41.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yhew head region tab input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YE bs)+64<=w2n log ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycp bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->YgA head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf u ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run Outer AboveBuf EndBuf(Rt&Old).
split.
{ exact(proj1(Qc2v.YhPy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run _ Rt)). }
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
destruct(Yk9 s ws bs item(proj1 Cx)Placed)as(Base&Span).
refine(YJE _ _ _ _ _ _ _ Old _).
exact(YheB bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr L ws item kb tab M0(reached_trans _ _ _ _ _ _ Site Path)Base Span Sep Order High After(conj RM(conj Index(conj Floor All)))K At(Cache ws item kb Cx)Arg Key Run(YyX _ _ _ _ _ _ Outer Old)ltac:(lia)AboveBuf EndBuf).
Qed.
End Loss.
End QcBr.
Module QcBs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfR Qbz4 Qbcq QFf Qbz1 QbnH QI5 QCi QWa QbzA Qbl5 Qbl6 Qzv QyV QbzC QbzD QMm Q9A Qbgk Qdl QbZ QE5 QbWs Qas QZ QT QU Qb1 Qan QaF Qaa Qap QaE QQ Qba Qac Qai QJ Qab Qaj QY QaR QN Qkc Qc5 QG Qaz Qc2t Qc2G Qc2u Qc2v QcBq QcBr QcAJ Qc41.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yhex(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycp bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\band_state head bs tx msg fence first region tab log buf en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Definition Yhey(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaE after ev rec/\band_state head bs tx msg fence first region tab log buf after/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ You u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycp bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem Yhez input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YgA head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhex start kb post last ev rec ca o ->exists hit,Yhey start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack Outer AboveBuf EndBuf(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Res&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(Yhev s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run Outer KeyGap ltac:(lia)EndBuf Res)as(u&t&v&At&A&KeyU&Lu&Ry&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
pose proof(Yhew s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit Outer AboveBuf EndBuf Ry)as Rel.
destruct(YhJi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgjX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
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
split.
{ exact(band_state_frame head t after bs tx msg fence first region tab log buf E Rel). }
split;[exact(Yj6 start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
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
End QcBs.
Module QcBt.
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
Import Qbcd Qas QZ QT QU Qrz QQ QJ Qab Qnu QaJ QaR QN Qau Qat QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaD QcAI Qc41 QcAH QeK Qas QZ QT Q9Y QU Qaa QQ QbF QJ Qab QhN QaJ QaR QN Qau Qaz Qby QzD.
Import Qnu QcAO QcAJ QcAK.
Theorem Yhf0 {F}(x y:state 64 F)addr val bs pl rows n bo arr tx log builder msg fence first head region outer buf:mapped x ->Yak x bs pl rows n bo arr tx log builder msg fence first ->Yfp x bs 72 20 addr ->Ya x(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->YgA head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf y.
Proof.
intros M RM Q A Mark Initial Gap L(Rt&Old).
pose proof(YyX _ _ _ _ _ _ Initial Old)as Seed.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 x bs tx msg fence first O)by exact(YrV x bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
assert(Post:Y7 y bs tx msg fence first O/\YgA y bs outer/\frozen O bs x y).
{
pose proof Q as(hp&row&H&Slot&_).
destruct(Yp7 x y bs(Yo row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(Yhct outer bs tx msg fence first O BsR TxR MsgR x x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body(conj RO(conj Seed(fun _ _=>eq_refl)))).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot).
}
destruct Post as(ROz& (_&Final&_) &Fz).
split;[exact(YeA y bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
refine(YJE _ _ _ _ _ _ _ Old _).
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yds(YE bs)(YCW buf)).
split;[left;right;auto|unfold YD,Yds;rewrite Yhca by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YD;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcBt.
Module QcBu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbcY QWa QSI QbcG Q9A Qbca QEF Qbwv QE5 QbWs Qas QT QU Qkq Qb1 Qap QaE QaY QQ Qac QJ Qab Qaj Qbv Qae9 QaR QN Qa7 Qc2O Qbyz QcBR QcAJ Qc41 Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem Yhf1(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YyJ x(load_table(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YsG,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout Outer KeyGap B128 Held.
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
exact(band_state_frame head z(set_locals(locals x)z)bs tx msg fence first region tab log buf eq_refl(YheS head region tab x z ev rec YnJ p l sh _ bs pl rows n bo arr tx log buf msg fence first M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe))Outer KeyGap B128 Held)).
Qed.
Definition Yhf2(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Ygg u/\Yj u=Yj post/\ evaluate(YsG,u)=(None,w) /\reached after_sender post YgYx w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ (storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf w) /\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgYx,w)=(o,final) /\Yj last=Yj final.
Theorem Yhf3(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YyJ post(load_table(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf post ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->YgYm post last o ->Yhf2 start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Outer KeyGap B128 Warm.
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
pose proof(Yj6 start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(YhJN s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(Yhf1 start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Outer KeyGap B128(band_state_frame head post u bs tx msg fence first region tab log buf Eq Held)).
Qed.
End Loss.
End QcBu.
Module QcBv.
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
Import Qbf Qbae Qbmt Qah QaU QbR Qaj Qnc QCm Qbcb QWa Qbyz Qe5 QbcG QyT Q9A Qbca Qbco Qbnu Qbmo QE5 QEU Qas QT QU QeY Qb1 Qan Qap QaE QQ Qba QYW Qac Qai QJ Qab QY QaR QN QG Qa7 Qc2p Qc2G QbnH QHf QcBu QcB0 QcAJ Qc41 QcAg Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Yhf4 head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in 88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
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
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)Outer KeyGap LogBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(YhdQ head y _ bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yhf5(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YWE v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ (storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YWE,v)=(o,final) /\Yj last=Yj final.
Theorem Yhf6 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yhf2 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yhf5 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(u&w&fin&_&_&_&At&Key&L& (LayoutX&Res) &_&High& (owns&R&Own) &Run&Exit).
destruct(YgZ3 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgZN input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:YsE en z ws bs).
{ exact(Ygyo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(Yhf4 head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhg w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhE z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QcBv.
Module QcBw.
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
Import Qbcq QFf QWa Qbz0 QFY QbcI Q9A QbnH QHf QE5 Qas QZ QU Qap Q7k QaE QQ Qac QJ Qab QY QaR QN Qc2q Qbz1 Qc2G QcAJ Qc41 QcBM Qaz QcBv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yhf7(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YIm v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YIm,v)=(o,final) /\Yj last=Yj final.
Theorem Yhf8 start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yhf5 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\Yuw ev rec v last/\refund_path v last) \/Yhf7 start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZd ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YUd post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yuw ev rec v final).
{ refine(YgXo ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhJS v final ev Fr(conj G(conj D(conj B W))))(YEd final last Exit))].
exact(YvR ev rec v final last Back(YHl ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YUd post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y2c start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJS v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(YheL head v u bs tx msg fence first region tab log buf Outer Order EndBuf(YhJS v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QcBw.
Module QcBx.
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
Import Qbae Qe5 QyT Qbcv Qbmt QEU Qah QaU Qaj Qfv QCm Qbcq QFf QWa Qbz1 Qbz2 Qbcx QbcG Q9A Qbca QE5 QbWs Qas QZ QT QU Qkq Qb1 Qan Qap QaE QQ Qba QYW Qac Qai QJ Qab QY QaR QN QG Qa7 Qc2r QcAJ Qc41 QcBM Qaz QcBw QcAO QcAK QcAH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem Yhf9 head region tab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf x) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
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
destruct(YgZp input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhE mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb e bs tx msg fence first target(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ destruct(band_state_frame head en e bs tx msg fence first region tab log buf eq_refl Prior)as(Re&Old).
destruct(Yhcv input ctxt s0 k e mid value lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P Get(N.le_trans _ _ _ Time T) (proj1 Ix)Sponge target Tk Bk eq_refl Re(YyX _ _ _ _ _ _ Outer Old)KeyGap LogBuf EndBuf)as(Rmid&Band).
exact(band_state_frame head mid x bs tx msg fence first region tab log buf eq_refl(conj Rmid(YJE _ _ _ _ _ _ _ Old Band))). }
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhg en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(YgwX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YhfA(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf x) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhfB input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yhf7 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->YhfA start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(w&fin&At&Key&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgZs w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Yhf9 head region tab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWs.Yj6 start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res))as(x&exit&SiteX&KeyX&Held&Lx& (Sx&Rx0) &Keep&Rest&Done).
pose proof(conj Sx Rx0)as StoredX.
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
End QcBx.
Module QcBy.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qju Qbcz Qbd7 Qbd6 QnM QaU Qnu Qkc QCm Qbcq QFf QWa Qbae Qbz3 Qbd4 Qe5 QbcG QyT Q9A Qbca Qbd8 Qbmo QE5 QbdB QEU Qas QZ QT QU Qkq Qb1 Qan Qap QaE QQ QYW Qac Qai QJ Qab Qaj QY QaR QN QG Qa7 Qc2s QbZ Qbnw QcAJ Qc41 QcBM Qaz QcBt QcBx Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhfC head region tab ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbV o ws item kb bs pl rows n bo arr tx log builder msg fence first ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Ycb en z bs tx msg fence first ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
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
intros Pass Seed KeyGap EndBuf(Rx&Old);split;[exact(Pass _ Rx)|].
intros q I;rewrite<- (Old q I).
apply(window_low _ _ _ _ _ _ Out);pose proof Seed as(_&_&Bt0&Tk);destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YhfD(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf z) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhfE input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->YhfA s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->YhfD start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al Seed KeyGap B128 EndBuf(x&exit&z&v&final&At&Key&L& (Stored&Res0) &Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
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
set(Ok:=fun u:S=>C u/\Hold u/\band_state head bs tx msg fence first region tab log buf u/\YsE x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Px&Band&Keep).
refine(conj(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhE a b _ _ _ _ _ _ E H)(conj(band_state_frame head a b bs tx msg fence first region tab log buf E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Pm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygyz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(Yhf0 m y ca r bs pl rows n bo arr tx log builder msg fence first head region tab buf(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Seed KeyGap B128 Pm)as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La&Ra&Pa&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Ygyy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YhfC head region tab ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held Seed KeyGap EndBuf Pa)as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Pz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YUd x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QcBy.
Module QcBz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfR Qbz4 Qbcq QFf Qbz1 QbnH QCi QWa QbzA Qbl5 Qbl6 Qzv QyV QbzC QbzD Q9A Qbgk Qdl QbWs Qas QT QU Qap QaE QQ Qac QJ Qab QY QN QG Qc2t Qc2G Qc2u Qc2v QcAJ Qc41 QcBM Qaz QcBs QcBy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem YhfF start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycp bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->YhfD s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yhex s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F Outer KeyGap EndBuf(p&v&final&At&CA&Val&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&End).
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
pose proof(Y2c start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJS p en ev Fr G)Stored)as Storage.
pose proof(YheL head p en bs tx msg fence first region tab log buf Outer KeyGap EndBuf(YhJS p en ev Fr G)Res)as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymd bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QcBz.
Module QcC0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QCm QbeD QbcX QfZ QbcG QEb Q9A Qbca Qbgj Qdl QE5 QEU Qas QT QU Qkq Qb1 Qan Qap Qah QaE Qf8 QQ Qba Qka Qai QJ QaU Qab QY Qnc QN QG Qa7 Qc2G QHf QcAO QcAN QcBM QcAJ QcAK QcAH Qc41 Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhfG head region tab input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys Yby en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YK6 en x ev ->reached Yby en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycp bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post Outer KeyGap LogBuf EndBuf Prior.
pose proof(proj1(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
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
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(band_state_frame head z post bs tx msg fence first region tab log buf eq_refl _).
assert(Initial:band_state head bs tx msg fence first region tab log buf g).
{ refine(YheL head pre g bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory pre g _)Prior).
destruct Frame as(Gl&Dom&Byte&Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
destruct Initial as(Rg&Old).
pose proof(YyX _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state g bs tx msg fence first region tab log buf z)by exact(conj(proj1 Held)(YJE _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhcs input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yji en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
destruct(YlJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhcv input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QcC0.
Module QcC1.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import QbfW Qbns Qbz4 QbdG Qbdm Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 QyV QbzE Qbgj QbnH QZ Qaw Qhh Qwr Qaa QbFL QcB Qba Qih Qc2n Qc2h Qc2o Qc2w Qc2p Qc2q Qc2r Qc2s Qc2t Qc2G QmW QbcU QBv QXZ Qbz5 Qbz6 Qbz8 QbcG Q9A QO0 Qbgd QbgI QEF QE5 QbWs Qbdr Qas QT Qkq Qb1 Qan QaF QbQ Qap QaG Qft QaE QaV Q6b QaM QQ QaH Qbc Qac Qai Qb4 QJ Qab QY QN QG Qaz Qa7 Qdl Q18 Qbu QbJ Qc2g Qc2E QbdE Qbo QcAJ QcBM Qc41 QcBp QcBz QcBs QcC0 QcBu QcBv QcBw QcBx QcBy.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhfH head region tab(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE s ev rec ->YcA bs tx msg fence first s ev ->Yqc s ev rec -> (exists tail root stack,YaC s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjM(YEp second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->reached(creation_body second)h Yby en ->Y47 u en mid y r ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YCU s pre ev rec ->Yfn bs tx msg fence first pre ->Q pre ->evaluate(Yby,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgjG en mid ev bs tx msg fence first o ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y).
Theorem YhfI head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YgA head bs tab ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhet head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhfH head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Next. unfold YhfH.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Initial.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhfG s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP Outer KeyGap ltac:(lia)EndBuf Initial)as Wpost.
pose proof(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygym _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YheL head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wpost)|].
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
pose proof(Yhf6 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf(Yhf3 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Outer KeyGap B128 Warm))as Alive.
destruct(Yhf8 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YheL head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back(proj2 Sv))|].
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
pose proof(YhfB s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf Deploy)as Checks.
pose proof(YhfE s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Outer KeyGap B128 EndBuf Checks)as Collision.
pose proof(YhfF s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Collision)as Nonce.
destruct(Yhez s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Outer AboveBuf EndBuf Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Wafter&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YggX after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygyl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YheL head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wafter)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygh3 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Wafter).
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
End QcC1.
Module QcC2.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCm QmW QbcU QBv QXZ Qbz5 Qbz6 Qb8m Qbz8 QbWw QbcG Q9A QO0 Qbgd QbgI QEF QE5 QbWs Qbdr QLV Qas QT Qkq Qan QaF QbQ Qap QaG Qft Qzs QaE QoL QmL QaM QQ QaH Qbc Qac Qai Qct QJ Qab Qaj QY QN QG Qaz Qa7 Qdl Q18 Qbu QbU8 QbnE Qc2g Qc2E QbdE Qbo QcAJ QcBi QcC1 QcBp QcBk QcBO Qc41.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhfJ anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YgA anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf s ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Outer BaseBS B128 AboveBuf EndBuf Prior.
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
pose proof(Yheo anchor region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Root Site Time Floor SP Before After Layout Good ltac:(exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1(proj1 X))))))Outer BaseBS AboveBuf EndBuf KeyGap)as Launch.
pose proof(Yheu anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Root Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Launch)as Opened.
pose proof(YhfI anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Root Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Opened)as Next.
refine(YheO s t anchor region tab op bs tx log buf msg fence first Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaX rr ->band_state anchor bs tx msg fence first region tab log buf pre).
{ intros pre rr Prefix Fl0.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yhem s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)Outer KeyGap ltac:(lia)EndBuf Prior)as(_&_&Held);exact Held. }
destruct(YRt h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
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
split;[exact(band_state_frame anchor pre y bs tx msg fence first region tab log buf Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiU pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJa s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YRT _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgjH en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcC2.
Module QcC3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcC2 QcAJ QcAZ Qb8m QbU8 QbWx QbWw Qc41 QmB QeJ QbgI QE5 QbWs QcE Qas QT QU Qan FrameIterationWork QaI QaE QoL QQ QaH Qbc Qai QJ Qab QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import ListNotations.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Definition YhfK {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->Yj y=Yj fin ->I mid ->I fin).
Lemma YhfL n:List.In n Yf2 ->n=240 \/n=245 \/List.In n[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164].
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)[240;245;241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164])Yf2=true)by(vm_compute;reflexivity).
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct In as[<-|[<-|In]];auto.
Qed.
Theorem YhfM input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ysm msg tx x ->w2n YG<=w2n pl ->YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->Yfn bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhfK head x t bs tx msg fence first region tab log buf ->YhdE[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf Fin.
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
assert(Kind:w2n op=240 \/w2n op=245).
{ destruct(YhfL _ Writers)as[H|[H|H]];[auto|auto|contradiction]. }
assert(Eq:Yj en=Yj x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yas _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(YhfJ head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8f msg tx x en eq_refl Orders) (Yox bs tx msg fence first x en Eq Read) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QcC3.
Module QcC4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qb55 Qb9S Qc41 QcAH Qb90 QZ QT QQf QzU Qaa QaE Qx2 QaR Qau Qat Qaz Qae QdB QbE.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo:Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yb7 x tx ->w2n tx<=lo ->w2n bs<=w2n tx ->YesC x log bs(w2n tx-w2n bs).
Proof.
intros(prior&State&Floor)Fields End Low.
destruct State as(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&_&Bind&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>exists i,w2n i<w2n count/\Yl x(YhU log i)0=Word tab).
destruct(Yf2a P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&Q).
destruct(proj1 Group r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*destruct Q as(i&Lt&T).
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
assert(Bound:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word(Yo r) ->w2n tx<=w2n(Yo r)).
{ intros off Io S;destruct(YY2 off Io)as(spec&Tin&_&Eq);subst off.
pose proof(Fields spec _ Tin S);lia. }
pose proof(YtX x hp r c k R Seg).
assert(A:w2n tx<=w2n(Yo r)).
{ destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- apply(Bound off);[cbn in Io|-*;tauto|exact S].
- apply(Bound 32);[cbn;auto|congruence].
- pose proof(Floor _ Reg);lia. }
unfold YU;lia.
*apply(Apart log YP c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;contradiction. }
intros i tab Lt T;apply Cover;[exists i;auto|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word tab ->exists r,Yo r=tab/\List.In r allrows).
{ intros off Io S;destruct(YY2 off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybv x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.
Lemma YhfN {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns tab buf:Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yb7 x tx ->w2n tx<=lo ->88<=w2n bs ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YgA x bs tab ->Y7 x bs tx msg fence first owns ->YLa x y log ->YpH x y bs tab log buf.
Proof.
intros Live Fields End Low Key LogHi Hi Seed Rt Pass.
destruct Rt as(h&os&fs&ws&Hp&_&_&Bt&Tx&Fm&M&H&_).
assert(Fit:forall u,Yn x u ->w2n bs+(w2n tx-w2n bs)<=w2n u).
{ intros u Hu;unfold Yn in Hp,Hu;rewrite Hu in Hp;injection Hp as<-;lia. }
destruct(Pass bs(w2n tx-w2n bs) (fun _=>False)Low ltac:(lia)Fit(journal_before_transaction x bs pl rows n bo arr tx log address builder msg fence first lo Live Fields End ltac:(lia)))as(_&Words).
destruct Seed as(_&_&L&R).
intros a P;apply Words;unfold YD.
destruct P as[A|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt log);lia);lia.
Qed.
End QcC4.
Module QcC5.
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
Import QaD QcAK QcC4 QcAI Qno Qc41 QA1 QcAH Qup Qas Qb3 FrameIterationWork Qa3 QaE Qbp QaP QQ QaH Qab Qm2 QaR QN Qat Qaz.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaR QbS0 Qup Qno QaE Qab QJ QzL QcK Qgl FrameIterationWork Qdz QsB Qm2 Qag QfD Qlx.
Import QcC3 QcAJ Qnc.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\YpH head x bs tab log buf).
Definition YhfO(x y:state 64 F):Prop:=forall mid ep fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->evaluate(Ygx,ep)=(None,fin) ->Yj y=Yj fin ->G ep ->I ep ->I fin.
Theorem YhfP x y:mapped x ->G x ->L x ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->YgA head bs tab ->YhfO x y ->YhfK head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Seed Child mid fin Site Frame Done Run End(Rm&Km).
destruct(YeuV mid fin Done Run)as(ep&_&Epi&Branch).
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YzM;[exact Frame|exact Live]).
pose proof(YyX _ _ _ _ _ _ Seed Km)as Em.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After ltac:(lia)Addr Epi)as((Ge&Pres) &_&_&_&Pass).
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(YhfN mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
pose proof(conj(Pres X Rm)(YJE _ _ _ _ _ _ _ Km K):I ep)as Ie.
destruct Branch as[(Stop&Root)|(Test&At&Arm)].
- destruct(evaluate_invariants _ _ _ _ Root)as(D&_&B&_).
pose proof(YI _ _ _ _ Epi M)as Me.
split.
+refine(Yji ep fin _ _ _ _ _ X(proj1 Ie)D B _ _).
*intros k InK;refine(Yao k(fun _=>false)_(YoO,ep)(proj1 Me)_ _ _ Root).
-- apply forallb_forall;intros item _;reflexivity.
-- destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
*intros;now rewrite(YO6 _ _ Root).
+intros q InQ;rewrite(YO6 _ _ Root);exact(proj2 Ie q InQ).
- exact(Child mid ep fin Site Frame Epi Test At Arm End Ge Ie).
Qed.
End Driver.
End QcC5.
Module QcC6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgl QaA QgH Qh6 QbQ Qb4 QN QQ QtD Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA1 Qb5 QaG Qas.
  Import QcAP QcAJ Qc41 Qaz.
Theorem YhfQ {F}(head s t:state 64 F)bs tx log buf msg fence first region tab:YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->mapped s ->band_state head bs tx msg fence first region tab log buf s ->Ycs t ->evaluate(Yyh,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Seed KeyGap EndBuf Ms Old Stack Run.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yvn en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y9s head s _ bs tx msg fence first region tab log buf Seed KeyGap EndBuf D B Keys _ Old).
intros q Q;apply Words;lia.
Qed.
End QcC6.
Module QcC7.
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
Import QaD QcAI Qno Qc41 QA1 QcAH Qup Qas Qb3 FrameIterationWork Qa3 QaE Qbp QaP QQ QaH Qab Qm2 QaR QN Qat Qaz.
Import QcC5 QcC6 QbSF.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaR QbS0 Qup Qno QaE Qab QJ QzL QcK Qgl FrameIterationWork Qdz Qm2 Qb4 QfD Qlx.
Import QcC3 QcAJ.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\YpH head x bs tab log buf).
Definition YhfR(x y:state 64 F):Prop:=forall mid ep fin en z result,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->evaluate(Ygx,ep)=(None,fin) ->Yj y=Yj fin ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->G en ->I en ->I z.
Theorem YhfS x y:mapped x ->G x ->L x ->Ycs y ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->YgA head bs tab ->YhfR x y ->YhfK head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Stack Fit Low Before Key Hi Bt After Addr Seed Child.
refine(YhfP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y Mx Gx Live Fit Low Before ltac:(lia)Hi Bt After Addr Seed _).
intros mid ep fin Site Frame Epi Test At Arm End Ge Ie.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(YI _ _ _ _ Epi M)as Me.
destruct(Yg9P ep fin Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Pass:forall a b,Yj b=Yj a ->I a ->I b).
{ intros a b E;exact(band_state_frame head a b _ _ _ _ _ _ _ _ _ E). }
specialize(Child mid ep fin en z).
destruct Exit as[(rv&Return&FrameZ)|(exn&Throw&h&u&H&Catch&U)].
- exact(Pass z fin FrameZ(Child _ Site Frame Epi Test At Arm End Same Visit(or_introl(ex_intro _ rv eq_refl))Return Gen(Pass ep en Same Ie))).
- pose proof(Child _ Site Frame Epi Test At Arm End Same Visit(or_intror(ex_intro _ exn eq_refl))Throw Gen(Pass ep en Same Ie))as Iz.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact Me).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Throw Men)).
apply(Pass u fin U).
refine(YhfQ head h u bs tx log buf msg fence first _ tab Seed ltac:(lia)Bt Mh(Pass z h H Iz)_ Catch).
change(Ycs(Yj y))in Stack;rewrite End,U in Stack;exact Stack.
Qed.
End Driver.
End QcC7.
Module QcC8.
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
Import QT QN Qap QQ Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qaa QgM Qae QCd Qby.
Import alignment.
Import QrX.
Import Q7x Qpy QJ QSt QaQ Qat QbEW QbEX Q1J QA1 Qas QbOp QcAP QcAJ Qc41 Qaz QbZ.
Theorem YhfT {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfzD s ev fence ->G s ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv& (Warm&Fields) &Old) (_&_&Bt&Tk)High EndBuf(R0&Old0).
destruct(YfzE s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)as(Early&Accounts&Names&FT).
destruct(YfS6 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(_& (hp&old&fresh&warm&Lay&LK)).
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(hs&top&Hs&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1 Lay)as(H&_&_&_&Tx&_&MF&_).
assert(hs=hp)by(unfold Yn in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split.
- exact(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 Lay)Hst Al Span BG TG D B LK _ R0).
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import QMy QvD QAJ Qbo QDD QzB.
Theorem YhfU {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfzD s ev fence ->G s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow Seed High EndBuf B0.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YfzF head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU&_).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0(YBg p)u t ev rec 1 r(YdfJ p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
refine(Y9s head u t bs tx msg fence first region tab log buf Seed High EndBuf D B _ Low _).
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YhfT head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab M Fr Ix Valid SetData Pl Bo Floor Inv Seed High EndBuf B0).
Qed.
End QcC8.
Module QcC9.
Import Qb8r Qco Qb2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb8k Qb8y QEo Qco Qko Qab.
Import Qb8z QcAJ QcAI Qc41 QbZ Qaz QaD Q9a Qas QjU Qb2 QJn QT QU Qx5 Qaa Qap QQ QAJ QvD QbEB Qay QN Qao Qae.
Theorem YhfV {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage tab region:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->YfF s bound child account storage ->Ybi s child msg ->YH child ->evaluate(YiJ,s)=(None,t) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->region b len) ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call(_&_&Bt&Tk)High EndBuf IncludeR(Rt&Old).
pose proof(proj1 Inv)as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Gr&_).
destruct(YWl s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_&A&K).
pose proof Access as(AT&KT&_);pose proof Links as(LA&LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:YjZ s msg 152).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists account;split;[rewrite AT,LA;apply Ybx|exact A]. }
assert(AK:YjZ s msg 160).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists storage;split;[rewrite KT,LK;apply Ybx|exact K]. }
destruct(Yf18 en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover(Yf0N s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv) (proj1(proj1 Orders)) (Yf1A s en msg 152 eq_refl AA)(Yf1A s en msg 160 eq_refl AK)Links Fr Body)as(_&_&_&_&Early&_).
destruct(Yaz YA(Yh guestFn_rollback_child_access)en)as(k&Debit).
split.
- destruct(YfRA en last bs tx msg fence first(band_owns region bs buf)child bound account storage ret k M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links(Ya0 s en _ _ _ _ _ eq_refl _ Rt)ltac:(left;apply IncludeR;left;left;left;split;reflexivity)ltac:(left;apply IncludeR;left;right;split;reflexivity)ltac:(left;apply IncludeR;right;split;reflexivity)Body Debit)as(_&Post&_).
exact(Ya0 last(set_locals(locals s)last)_ _ _ _ _ eq_refl _ Post).
- pose proof Rt as(_&_&_&_&_&_&_&_&Tf&Fm&_).
intros q Iq;change(memory last q=memory head q);rewrite Early;[exact(Old q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcC9.
Module QcCA.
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
Import QN QT QQ QaT QU Qaa QZ QrX QeR QaQ Qap QUO QbAW QbAX QPS Qmt Q74 QbAg Q8g QCn QRk QA1 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Import QbOs QcAJ Qc41 QbZ Qaz.
Theorem YhfW {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s -> (forall hp old fresh warm,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ s parent P/\Yws s P) ->evaluate(Ydt,s)=(None,t) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Gap Ch(Stack&Handles)Pl Bo(Inv& (Warm&Fields0) &Old)Sites E(_&_&Bt&Tk)High EndBuf(R0&Old0).
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf74 s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf76 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YfzO bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf7E s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf7a s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,Yf75 bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i YB3 ->Yl t parent i=Yl s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf70 s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
split.
- refine(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layout P A Span _ _ Dom Byte LK _ R0);apply Keys;cbn;auto.
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcCA.
Module QcCB.
Import QaD.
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
Import QT QN QU QZ Qap QaG QQ Qao Qay Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qaa QgM QCd Qby.
Import alignment.
Import QrX.
Import Qpy QJ QSt QbD QaQ Qat Q1J QA1 Qas Qb3.
Import QoL QVK QbOp Qb8z QvD QAJ QjU Qb2 QV7 QDD QcU QcAP QcAJ Qc41 Qaz QcC8 QcC9 QaD.
Theorem YhfX {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YAa u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfzD u parent fence ->G u ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv&Ord)Run Flow Seed KeyEnd EndBuf B0.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:YfzD c parent fence).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNQ a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold YfzD;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yf1B head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y M Name(fun _ _ W=>or_introl W)Inv Ord Ru(YoC s u child msg Mem Links)Fc Roll)as(Ta&Oa&_).
pose proof(Yf1C head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
pose proof(YhfV head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y tab _ M Name(fun _ _ W=>or_introl W)Inv Ord Ru(YoC s u child msg Mem Links)Fc Roll Seed KeyEnd EndBuf(fun _ _ W=>or_introl W)B0)as Ba.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhfU head c t YAM parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow Seed KeyEnd EndBuf _).
refine(Y9s head a c _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf D B(fun k _=>Y7A a c None k(proj1 Ma)Account)_ Ba).
destruct Fr as(Pf&Roof&_).
intros z Bound;apply(YNQ a c parent None(proj1 Ma)Act Account z).
intros i I E;subst z;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616 in*.
rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcCB.
Module QcCC.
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
Import QN QU Qap QQ QJ Qaa QaG QaQ QcI QvD Qa4 QzB QSh Qcf QbI QA1 QtD Qb5 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcAP QcAJ Qc41 Qaz.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs tx msg fence first tab log buf:word 64)(region:word 64 ->N ->Prop).
Context(Seed:YgA head bs tab)(High:w2n(YE bs)+64<=w2n tx)(EndBuf:w2n buf<=w2n tx).
Let Good:=band_state head bs tx msg fence first region tab log buf.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)(Yag true::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)(Yag true::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhfY(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->Yyr s scratchStart hi ->evaluate(YtP,s)=(None,t) ->Good s ->Good t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(YdeT s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Y9s head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply K;now left].
Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhfZ(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yj3,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(Y9s head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply HK;lia].
Qed.
Import QtL QL2 Qmt QcL QCd QAJ QCo Qag Qcu QaG.
Lemma Yhfa root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->hi+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart hi)) ->evaluate(Yj4,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->Yyr u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms YjW u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlG u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YhfY u t hi(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Yhfb root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH ev ->YF s ev ->hi+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart hi)) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yhfa root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YhfZ u t ev _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Suffix.
End QcCC.
Module QcCD.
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
Import QN QT QQ QaT QU QZ QrX QaG QaQ Qap QUO Qmt Q74 QCn QRk QA1 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcAJ Qc41 Qaz QcC8 QaD QzB QcCA QbOs QcCB QcCC Qb3 QDD QCd QbOr QvD QJ QoL Qb2 QbD QBa QaQ QtL QSh QAJ.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem Yhfc root(start s u t:state 64 F)kind child parent previous rec r hi tab:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ u ->hi+32<dimword 64 -> (forall p v,(p=YjW \/p=YlG) ->reached root start p u ->evaluate(p,u)=(None,v) ->Yyr v scratchStart hi) ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ u parent P/\Yws u P) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,u)=(Some r,t) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run Seed KeyEnd EndBuf B0.
apply(Yhfb head bs tx msg fence first tab log buf _ Seed KeyEnd EndBuf root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(YhfX head s u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Joint Ch Fr Low Gap Parent M Name Active Buf(Ydfb u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)View Pl Bo(or_introl(proj1 Su))Gu Arm OK Seed KeyEnd EndBuf B0).
- unfold YlG in Arm,Site.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Arm OK)as(c&Succ&End).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
injection View as Mem Dom Be.
assert(Zero:Yl c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold YB3;cbn;tauto).
unfold Yl;rewrite Mem;exact(proj1 SO). }
refine(YhfU head c v YuE parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(or_intror eq_refl) (YI _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK Seed KeyEnd EndBuf _).
exact(YhfW head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab M Fr Above Name Active Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Dispatch.
End QcCD.
Module QcCE.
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
Import QN Qap QQ QaQ Qb2 QoL QrX QbD QA1 QBa Qas QbOs QdU QZ QT QbS3 QbOt QbS4 QPW Qc8 QL9 Qcs Qey QfB QY5 Qct Q1J QtD Qdu Qb5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcAP QcAJ Qc41 Qaz QaD QcCD Qb3.
Theorem Yhfd {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ya9 s child rec ->Yju s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YX7 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf s ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run Seed KeyEnd EndBuf B0.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf).
assert(Iu0:I u).
{ refine(Y9s head s u _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Keys;now right.
- intros;now rewrite Mem. }
assert(Gl:I last).
{ refine(Yhfc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop finish_body s s u last kind child parent previous rec result(w2n parent)tab Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch Seed KeyEnd EndBuf Iu0).
intros p v Which _ Arm.
exact(Yg8y head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
exact(band_state_frame head last t _ _ _ _ _ _ _ _ _(eq_sym End)Gl).
Qed.
End QcCE.
Module QcCF.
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
Import QaD QcAI Qno Qc41 QA1 QcAH Qup Qas QZ Qb3 FrameIterationWork Qa3 QaE Qbp QaP QQ QaH Qab Qm2 QaR QN Qat Qaz.
Import QcC5 QbSF.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QJ QzL QcK Qgl FrameIterationWork Qdz Qm2.
Import QcAJ Qno QbSK QmB QA1 QbS0 QbgI Qup QcE QZ QfD Qlx QaE QoL QQ Qab QaR QN Qbma QaD Qas QcC7 Qbmb QcCE Qb1c.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\YpH head x bs tab log buf).
Definition Yhfe(x y:state 64 F):Prop:=forall mid ep fin en z result,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->evaluate(Ygx,ep)=(None,fin) ->Yj y=Yj fin ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->G en ->I en ->(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yl en ptr 16=panSem.Word(n2w 2)) ->I z.
Theorem Yhff start x y:mapped x ->G x ->L x ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YgA head bs tab ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yfn bs tx msg fence first x ->Yhfe x y ->YhfR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Pl Bo Seed Sep Bank Joint Read Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YzM;[exact Frame|exact Live]).
assert(Cut:clock mid<=clock x)by(pose proof(Y34 _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
destruct(Ygw2 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en M Gm Gen Lm Fit Before After ltac:(lia)Addr Frame Cut Sep Bank Joint Read Epi Test Same)as[(Entry&_)|Tag].
- assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi M)).
destruct Entry as(J&child&rec&parent&prev&kind&message&St&Link&Kind&Above&Saved&Fr&Lo&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Rlog).
exact(Yhfd head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Men Gen J St Link Kind Above Saved Fr Lo Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval Seed ltac:(lia)Bt Ien).
- exact(Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien Tag).
Qed.
End Driver.
End QcCF.
Module QcCG.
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
Import QbmR QbyA Q2k QA1 Qbh0 QbRJ Q3q Q5D Qup Qby1 Qbmf Qby5 Qby2 Qbxn Qc7k Qbgz Q9a QbjE QXj QbWt QbmT Qb5 Qas QZ QU Qaa QaG QbD QrX QoL QQ QL9 QPW QvD Qct Qab QtD QaR QN Qdu QdU Qbbp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcAP QcAJ Qc41 Qaz QaD QcCB Qb3.
Lemma Yhfg(head mid x:S)bs tx msg fence first tab log buf region parent prev:Yj x=Yj(YfY mid parent prev) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf mid ->band_state head bs tx msg fence first region tab log buf x.
Proof.
intros X Seed KeyEnd EndBuf B0.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjt) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
refine(Y9s head mid x _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Names;now right.
- intros;now rewrite MemX.
Qed.
Lemma Yhfh(before s mid x v:S)o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in mapped s ->mapped mid ->G mid ->Yr0 s mid bs tx msg ->Ygkw s mid child ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory s a) ->Yj x=Yj(YfY mid parent prev) ->mapped x ->Ya x(strlit "child")child ->evaluate(YjW,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf mid ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf v.
Proof.
intros G builder M Mid Gm Replay Safe Parked Return High X Mx Name Arm Flow PlF BoF Seed KeyEnd EndBuf B0.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YOe child a Fc(or_intror L)))).
pose proof Safe as(Keep&Keys).
assert(St:Ya9 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygl5 s mid child child Safe Fc(or_introl eq_refl)Pl). }
destruct(Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YfD bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygl6 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygl6 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjt) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(BufferX:Yad x parent).
{ apply(YjP mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(Gx:G x).
{ eapply YwU;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
refine(YhfX head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow Seed KeyEnd EndBuf _).
exact(Yhfg head mid x _ _ _ _ _ _ _ _ _ parent prev X Seed KeyEnd EndBuf B0).
Qed.
End QcCG.
Module QcCH.
Import asm.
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
Import QbcW QbyA Qby2 Q9a QbjE QbWt QbOs QbOt Qas QZ QCd Qa4 QU QDD QXI Qmt Qaa Qap QaG QrX Qbo QQ QPW Qct Qab QN QMy Q74 QbcV QA1 QtD Qb5.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yag true::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcAP QcAJ QcCA Qaz Qc41.
Theorem Yhfi(head s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first region tab:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow Seed KeyEnd EndBuf B0.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgYc s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(YBq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya9 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0 push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(Y9s head s t _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Be _ _ B0).
- intros k InK;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
apply Keys;apply in_or_app;now right.
- intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption.
Qed.
Theorem Yhfj(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhIB head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf u ->band_state head bs tx msg fence first region tab log buf v.
Proof.
intros builder Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok Seed KeyEnd EndBuf B0.
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
refine(Yhfi head c v parent previous o bs pl rows n bo arr tx log buf msg fence first region tab Mc Fr Low Gap Bc Ic Tail Ok Seed KeyEnd EndBuf _).
exact(YhfW head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab Mu Fr Above Ch Iu Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End QcCH.
Module QcCI.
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
Import HostMemory.
Import asm.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD Qju Qc7m QbmR QbxT Qc7K QbyA Qbh4 Qhe Qno Qbh0 Q5D Qc7l Qbgz QXj QbOf QE5 QbWs QbWt QbmT Qas QZ Qag QjO Qcu Qcs QzB Qvo QbRL QaG QaE QbP QL2 QQ Qac QJ Qab QaS QY QN QG QcL QbOr Qup QA1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QcCC QcAJ QcCG QcCH Qc41 Qaz QaD Qb3.
Lemma Yhfk input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yk4 before en ->Yya before msg -> (exists ws item,Yay before ws item/\Yay en ws item) ->YEE bs pl rows n bo arr tx log buf msg fence first en ->Ytb before en child rec parent prev(n2w 2)message rest ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Qcs.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) -> (forall sn mid,Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaJ low(globals en) ->YaJ low(globals mid)) /\ ((exists L,YbN en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbN mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yay en ws item/\Ycm mid ws bs/\YlC pl bs msg item/\ YbV mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhWn head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->let I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in(forall sn mid,reached Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcH,sn)=(None,mid) ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid ->I en ->I mid) ->I en ->I z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved)Outer KeyEnd EndBuf I ProtectPrefix Ie.
pose proof(ProtectPrefix sn mid Site Frame K Ch Ms Pre Gm Ie)as Im.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(Ye8 input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0&Empty0).
pose proof Target as(_&_&_&_&_&_&_&ParentFrame&_).
assert(Arms:forall t o,evaluate(Yj4,u)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->I t).
{ intros t o PrefixRun Flow.
destruct(YhGu _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)as(p&v&Name&Which&Seen&Run&FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in*.
assert(Eq:Yj x=Yj u)by reflexivity.
enough(BothEnd:I v)by exact(band_state_frame head v t _ _ _ _ _ _ _ _ _ FrameV BothEnd).
assert(Cell:Yl u child 160=Yl mid child 160).
{ unfold Yl;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z&Ret&Rest)],Which as[(F' &P)|(Z' &P)];try contradiction.
- subst p.
pose proof Parked as(_&ev&r&par&pr&tag&m& (_&_& (empty&Empty) &_) &_).
pose proof Target as(_&_&_&Fr&_&_&_&_&_&Act&_).
assert(Me:mapped sn)by(change(mapped(Yj sn));rewrite Frame;exact M).
assert(Ae:YF sn child)by(change(YF(Yj sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
destruct(Ygl2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
exact(Yhfh before en mid x v o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest M Mm Gm Replay(Ygl3 en sn mid child Frame Protect)Parked Target High(eq_trans Eq Shift) (path_mapped _ _ _ _ M Seen)Name Run Flow Pl Bo Outer KeyEnd EndBuf Im).
- destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhIC start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(YgkS en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
refine(Yhfj head x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo Ready Run Flow Outer KeyEnd EndBuf _).
exact(Yhfg head mid x _ _ _ _ _ _ _ _ _ parent prev(eq_trans Eq Shift)Outer KeyEnd EndBuf Im).
} }
enough(BothEnd:I last)by exact(band_state_frame head last z _ _ _ _ _ _ _ _ _(eq_sym End)BothEnd).
change(evaluate(Seq Yj4 Yj3,u)=(Some result,last))in Dispatch;rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Body).
+exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Body Mu)as Mt.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
exact(YhfZ head bs tx msg fence first tab log buf _ Outer KeyEnd EndBuf t last parent _ Mt ParentFrame Ev Dispatch(Arms t None Body(or_introl eq_refl))).
Qed.
End QcCI.
Module QcCJ.
Import Qc1 Qd4.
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
Import QI5 QbmR QbmZ Qc7H Qbmc Qc7K QbcD Qc7J QbkG Qc8A Qno QbWx QbWw QA1 QbgI Qup Qc7p QXj QE5 QbWs QbmT QZ QT Qaw Qan FrameIterationWork QaE QQ Qba Qac Qai QJ Qab QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qgl QuV Qdl QcCI QcAJ Qc41 Qaz QaD Qb3 QU Qcs QfD Qlx QjO Qbh0 QXj Qby2 Qas.
Definition Yhfl(start sys head:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:Prop:=let I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in forall x en child rec parent prev message rest,YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start x ->YEE bs pl rows n bo arr tx log buf msg fence first en ->Ytb x en child rec parent prev(n2w 2)message rest ->reached(Yh guestFn_process_unchecked_system_transaction)sys Qcs.finish_body en ->YcA bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->Yv8 en child rec ->mapped en ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->forall sn post,reached Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcH,sn)=(None,post) ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post ->I en ->I post.
Theorem Yhfm input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Ybo mid ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yj mid=Yj(dec_clock x) ->clock mid<=clock x ->G mid ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo mid ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->Yfn bs tx msg fence first mid ->Yya mid msg ->Yge mid bs pl rows n bo arr tx log buf address msg fence first lo ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yhfl start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->let I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in forall y ep en z result,evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yl en ptr 16=panSem.Word(n2w 2) ->I en ->I z.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs Outer KeyEnd EndBuf Deposit I y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two Ien.
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(Yj mid=Yj x)in X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-X;exact Mm).
pose proof(Yox bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(YhY7 mid x msg(eq_sym X)Clear)as Safe.
destruct(Ygw0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid) (Yj6 start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)Fit Before After Low Addr X Epi Test Same)as(M&Ge&Ce&H&R&Cache&_).
pose proof Bx as(Sep&Bank&Joint).
destruct(Y0N start x ep en Bank Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&_&_&_&_&_&_&_&_&Cur&_&_&Tag&_).
rewrite Cur in Ptr;injection Ptr as<-;rewrite Tag in Two;injection Two as ->.
pose proof(Ygw3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(YhWj start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(YhC x mid en tx msg(YgX x mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yl x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgXW x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L0&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L0|exact Base]. }
destruct(YhWm x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(Loc&Match0&Ex).
refine(Yhfk input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(reached_trans _ _ _ _ _ _ Sys Here)Flow _ _ Outer KeyEnd EndBuf(Deposit x en child rec parent prev message rest Bx Parked Target Here Loc Match0 Ex M Ge Live Ce)Ien).
{ intros sn post Frame Pre Ret.
destruct(YhWm x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
exact(YhXY kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yaa guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhWo input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yaa guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End QcCJ.
Module QcCK.
Import Qc1 Qd4.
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
Import QbmR QbmZ Qc7H Qbmc QbcD QbkG Qc8A Qno QbWx QbWw QA1 QbgI Qup QE5 QbWs QbmT QT Qan FrameIterationWork QaE QQ Qba Qai QJ Qab QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdl QcAJ Qc41 Qaz Qcs Qbh0 Qby2 Qas QcCJ QcCF Qb1c.
Theorem Yhfn input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->G x ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->Yfn bs tx msg fence first x ->Yya x msg ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->YgA head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yhfl start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->Yhfe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Gx L Cx Bx Rx Clear Logs Outer KeyEnd EndBuf Deposit mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien(ptr&Cur&Tag).
assert(Cut:clock mid<=clock x)by(pose proof(Y34 _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
exact(Yhfm input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab D Mstart Sys(reached_trans _ _ _ _ _ _ Path Site)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Frame Cut(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx) (YzM bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame L) (Yj6 start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Cx)Bx(Yox bs tx msg fence first x mid Frame Rx) (YhY7 x mid msg Frame Clear) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame Logs)Outer KeyEnd EndBuf Deposit fin ep en z result Epi Test At Arm Same Visit Flow Eval ptr Cur Tag Ien).
Qed.
End QcCK.
Module QcCL.
Import Qan Qb8q.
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
Import QcH QI5 Qbjk Qbjl QbjU Qno QA1 QbUq Qup Qbmo Qbja Qbjn Qas QZ QT QU Qmv Qwr QaE QcB QQ Qac QJ QaU Qab QY QaR QN Qau QJl Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaa QcAJ Qc41 QcAH Qaz QaD Qb3.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem Yhfo(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s YiK en/\ mapped en/\G en/\Live en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcI hp 32 a ->YD hp 32 a) /\ YgqG s en bs tx msg fence first hp/\Ygc s en tx msg/\Yr0 s en bs tx msg/\ Yk4 s en/\YsE s en pl tx/\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygqi s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(YmB _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgIW head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L;apply Band;lia).
pose proof(Ygqh s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(YgqH s en bs pl rows n bo arr tx log builder msg fence first hp next(YpV s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))) (YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(fun q L(U:w2n q+8<=w2n tx)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YD.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydo s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=YgqS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).
Context(outer:word 64)(Seed:YgA head bs outer)(KeyEnd:w2n(YE bs)+64<=w2n log)(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let Q:=(fun x y:state 64 F=>YpH x y bs outer log buf).
Let B:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)outer log buf.
Lemma Yhfp x y:YsE x y pl tx ->Q x y.
Proof.
intros R a W;apply R;destruct Seed as(_&_&Bt0&Tk);destruct W as[H|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Theorem Yhfq(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->B s -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->B x ->(forall a,YcI hash 32 a ->YD hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->B x ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->Step s t/\B t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Bs0 Publish Account.
destruct(Yhfo head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(YgqU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiK en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Q s x).
assert(Next:forall x y,I x ->Step x y/\Q x y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(YgqT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(YJE _ _ _ _ _ _ _ X Y)). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(YgqP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Here:forall x,I x ->B x).
{ intros x(((_&_&_&Pass&_) &_) &W);destruct Bs0 as(Rt&BW).
exact(conj(Pass _ Rt)(YJE _ _ _ _ _ _ _ BW W)). }
assert(Pfin:I fin).
{ refine(Ygqk en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(Yhfp _ _ Preserved))).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(YgqR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+apply Yhfp;intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite(Ydo x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px) (Here x Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Here x Px) (Inh key Key)Body Ty)). }
pose proof(Move fin t(YI _ _ _ _ Run M)Back Pfin)as Last;exact(conj(proj1(proj1 Last))(Here t Last)).
Qed.
End Rule.
End QcCL.
Module QcCM.
Import Qc1 Qd4 Qan.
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
Import QcH QfZ Qno QA1 Qbjq Qbmv QbjR Qbja Qas QZ QT QU Qan Qap QmG QaE QcB QQ Qba Qac Qai QJ QaU QY QaR QN Qau QG QdZ QcCL QcAN QcAO QcAJ Qc41 QcAK QcAH Qaz QaD Qb3 Qjr QEb Qf8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yhfr outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgqS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let B:=band_state head bs tx msg fence first region outer log buf in YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YDC s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx -> (Ycv bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v tab desc hash,reached main sys(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->B x ->YDC x child rec bs tx msg -> (forall a,YcI hash 32 a ->YD hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YpH x y bs outer log buf) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->B x ->YDC x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YpH x y bs outer log buf) ->Step s t/\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YDC x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(YgqD s x child rec bs tx msg Fr Safe Replay Child). }
refine(Yhfq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor outer Seed KeyEnd Hi Bt s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)B0 _ _).
- intros x y v tab desc h Hit Mx Px Bx.
exact(Publish x y v tab desc h(reached_trans _ _ _ _ _ _ Path Hit)Mx Px Bx(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Bx Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Bx Cx Key Run Ty)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:Ycv bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yca s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(Ygqn input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
pose proof(YpV x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gx)))as RM.
destruct Bx as(Rt&W);pose proof(YyX _ _ _ _ _ _ Seed W)as Ox.
assert(SB:w2n YG<=w2n bs)by lia.
destruct Ready as[LowKey|Held].
+destruct Reads as(Cache&Idx&_).
assert(Mode:Yet x bs tx key).
{ destruct LowKey as[L|H];[exact(Yp0 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(Ygo x bs tx key Idx Mode)as(Kp&Kb).
exact(proj2(Yhcs input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Kp Kb Key Rt Ox KeyEnd Hi Bt)).
+destruct(YlJ x bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(proj2(Yhcv input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Tk Bk Key Rt Ox KeyEnd Hi Bt)).
Qed.
End QcCM.
Module QcCN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qno Qb9F Qas QZ QT QU QaE QQ Qac QJ Qab QcF QlH Qks Qajr QN Qau QCK Qat QG Qae Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb90 Qc41 QcAH QQf QdB Qaz Qaa.
Theorem Yhfs {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret outer:let builder:=BuilderKeyBuffer buf in mapped start ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yl s tx off=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yb7 s tx ->YgA s bs outer ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->YpH s t bs outer log buf.
Proof.
intros builder Ms(prior& (rn&L&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&Cv) &_)Before After Field Slot T K V At Run Fields(_&_&Bt&Tk)Low KeyEnd EndBuf.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&Journal&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Yf1x s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
destruct(O hp rn H N off Field)as(q&Sq&Tr&Far&_).
assert(q=r)by(apply(Yba s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:YaT en next r).
{ apply(Y0U en hp next r);[|exact(proj1 Span)].
apply(Yfc s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjz s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YD,YU in*;lia. }
rewrite<-Addr in Te.
assert(Above:w2n tx+72<=w2n(Yo r)).
{ rewrite Addr;destruct(YY2 off ltac:(cbn in Field|-*;tauto))as(spec&Tin&_&Eq);subst off.
exact(Fields spec _ Tin Slot). }
set(X:=fun(b:word 64)n=>b=bs/\n=w2n tx-w2n bs).
assert(Sep:Yau X r).
{ intros b len0 c k[-> ->]Seg;pose proof(YtX s hp r c k Ready Seg).
unfold YU;lia. }
intros a W.
assert(Bounds:w2n bs<=w2n a/\w2n a+8<=w2n tx/\(w2n a+8<=w2n log \/w2n log+YP<=w2n a)).
{ destruct W as[Hq|[->| ->]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YJv en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists bs,(w2n tx-w2n bs).
refine(conj Low(conj _(conj _(conj(proj1(YfV _ r)Sep _ _(conj eq_refl eq_refl))_))));unfold YD;lia.
- apply Jf;lia.
Qed.
End QcCN.
Module QcCO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRV QeO QaD Qbk3 Qno QA1 Qb9F Qas QZ QT QU Qeu Qwr QaE QQ Qba Qac QJ Qab QcF Qm5 QbM8 Qks Qajr QN Qau QCK Qat QG Qaz QDL Qbz QaT Qae QbE Qa0 Qfu QcU Qc41 QcAH QQf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhft(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YgA head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->YpH s t bs root log buf.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)PL After Bo Arr Floor(Lo&Hi)Gap Key Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjU s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
intros(_&_&Bt&Tk)KeyEnd EndBuf Base a Aw;apply W.
destruct Aw as[A|[->| ->]];try rewrite Yq by lia;lia.
Qed.
Theorem Yhfu(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n log+YP<=w2n tx ->Yaj bs tx ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->YgA head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->YpH s t bs root log buf.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)After Order K Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&Ts&_&Tx&_).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx(Yo item)key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YgrB s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay(proj2 Slot))as(r&Addr&Ready&Apart).
rewrite<-Addr in T.
pose proof(Yv5 s en hp r Entry Ready)as Re.
intros(_&_&Bt&Tk)Gap EndBuf Base a Aw.
pose proof(proj2(proj1(proj2 Gs))spec(Yo item)Member(proj2 Slot))as Up.
assert(Above:w2n tx<=w2n(Yo r))by(rewrite Addr;lia).
set(X:=fun(b:word 64)n=>b=bs/\n=w2n tx-w2n bs).
assert(Sep:Yau X r).
{ intros b len c k[-> ->]Seg;pose proof(YtX s hp r c k Ready Seg).
unfold YU;lia. }
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
apply(YJv en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists bs,(w2n tx-w2n bs).
subst key;destruct Order as(Lo&Hi).
refine(conj Base(conj _(conj _(conj(proj1(YfV _ r)Sep _ _(conj eq_refl eq_refl))_))));[lia|lia|].
unfold YD;destruct Aw as[A|[->| ->]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yhfv(root:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yl s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->YgA head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->YpH s t bs root log buf.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as(prior& (rn&L&N&C&D&Tg&R&O&E&Cv) &Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&_&_&_&_&Gr&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0&outer&rws&_&_&Id& (_&Sl&_&_&H0&_&J&Cap& (Tr&LogO&_) &_) &_).
pose proof(Ydo s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YfrL QG.entry_call start s t hp log(Yo outer)key rn ret M H Lim FitLog J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ intros _ _ _ _ q _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:YaT en next outer).
{ apply(Y0U en hp next outer);[|exact(proj1 Span)].
apply(Yfc s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(Yjz s hp outer b len Tr Seg).
pose proof(YLf s hp log outer Tr LogO log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YD,YU in*;lia. }
destruct(Yf1x s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L(Yo outer)Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
assert(r=outer)by(exact(Yba s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(Ywu en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
intros(_&_&Bt&Tk)KeyEnd EndBuf Base a A.
assert(BoundsA:w2n a+8<=w2n tx/\(w2n a+8<=w2n log \/w2n log+YP<=w2n a)).
{ destruct A as[In0|[->| ->]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(YtX s hp outer c k Ready Hit).
unfold YD in Aw;lia.
- apply Jf;lia.
Qed.
End QcCO.
Module QcCP.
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
Import QcCO Qc41 QcAH QeO Qbk1 Qbk7 Qbjy Qbk4 Qbjz Qbjb Qno QA1 Qbja QZ QT QU QaE QQ Qba QJ Qaj QY QN QG Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear:= (Yh guestFn_destroy_storage).
Theorem Yhfw(root:word 64)input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Write:=fun x y=>Step x y/\Yl y tx 32=Yl x tx 32/\YpH x y bs root log buf in mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yaj bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->YgA head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Step s t/\YpH s t bs root log buf.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Seed KeyEnd EndBuf Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->evaluate(Yh guestFn_sk_make,x)=(Some(panSem.Return v),y) ->w2n(YE bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(Ygr1 head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run)as(A&B&_).
exact(conj A(conj B(Yhft root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run Seed KeyEnd EndBuf Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->Ya x(strlit "k")(YE bs) ->evaluate(Yep 24 "k",x)=(None,y) ->Write x y).
{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A&B&_).
exact(conj A(conj B(Yhfu root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Seed KeyEnd EndBuf Base))). }
assert(Delete:forall x y v tab key,reached QG.entry_call start(Yh guestFn_jdel)x ->mapped x ->G x ->Live x ->Yl x tx 32=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->evaluate(Yh guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(YgrG start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A&B&_).
exact(conj A(conj B(Yhfv root start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Seed KeyEnd EndBuf Base))). }
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(Ygqy input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a C=>eq_trans(Wy a C)(Wx a C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key(reached_trans _ _ _ _ _ _ Site Hit)Mx Gx Lx(eq_trans Eq Sl)T K Run))).
- exact(Lift s M(conj(YgqP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl(fun _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End QcCP.
Module QcCQ.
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
Import Qbjb Qno QA1 Qbja Qas QZ QT QJX QJs QU QaE QQ Qac QJ Qab Qaj QbMs QN QcAH.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Theorem Yhfx(outer:word 64) (s t:state 64 F)key ret:mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->YpH s x bs outer log buf ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\YpH x y bs outer log buf) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YpH x y bs outer log buf) ->Step s t/\YpH s t bs outer log buf.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\YpH s y bs outer log buf).
assert(Lift:forall x,mapped x ->Step s x ->YpH s x bs outer log buf ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|intros a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a C)].
exact(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y0H s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\YpH x y bs outer log buf ->P(Yj y)).
{ intros(Sy&Wy).
pose proof(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St(fun a C=>eq_trans(Wy a C)(Wx a C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(Yzb s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a C;now rewrite(f_equal fst E:memory y=memory s)];exact(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QcCQ.
Module QcCR.
Import Qc1 Qd4 Qan.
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
Import Qbjw Qbmr QfZ Qbjd Qbjf Qno QbjQ QA1 Qbmw QbjR Qbja Qbgg QT QU Qan Qap QmG QaE QcB QQ Qba Qai QJ QY QN QG QdZ QcCM QcAJ Qc41 QcAK Qaz QaD Qb3 Qas QcCN QcCP QcCQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yhfy outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgqS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let B:=band_state head bs tx msg fence first region outer log buf in YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->88<=w2n bs ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YDC s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx -> (Ycv bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->Step s t/\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Base Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(Yhfr outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx((Gx&Lx&_) &Hash)Bx _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygqa start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(YgqY start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(YgqC start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact(Yhfs start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v outer Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run(proj2(proj1(proj2 Gx))) (YyX _ _ _ _ _ _ Seed(proj2 Bx))Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YHs x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ben Ce Ke Run _.
assert(Keep:forall x,Step en x ->YDC x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(YgqD en x child rec bs tx msg Fr Safe Replay Ce). }
refine(Yhfx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)outer en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Wx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:Ycv bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yca en x bs tx msg fence first key ToJournal(Yca s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Ygqw start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy&Ly&Regions&Records).
destruct(YgqC start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact(Yhfs start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v outer Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval(proj2(proj1(proj2 Gx))) (YyX _ _ _ _ _ _(YyX _ _ _ _ _ _ Seed(proj2 Ben))Wx)Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YHs x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
exact(Yhfw outer input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Map Mx(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site Hit))Gx Lx PL Before After Output Array Floor Order Eval Seed KeyEnd Bt Base).
Qed.
End QcCR.
Module QcCS.
Import Qc1 Qd4.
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
Import QfZ QbkA Qbh4 Qno QA1 Qdl Q5D QbjR Qbk9 QZ QT Qcs Qan Qap QaE QQ Qba Qai QJ QY QN QG Qae Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcCR QcAJ QcAP Qc41 Qaz QaD Qb3 Qas Qaa.
Theorem Yhfz outer input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let B:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)outer log buf in YgA head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B en ->88<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YDC en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->returned_deposit s en mid child message ->B mid.
Proof.
intros D start G Live main B Seed KeyEnd Hi Bt B0 Low Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Fr Rlo Gap Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(YgrJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Ycp bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yl x message 32=Yl en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yl;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YOe _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yca en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(YgrI start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YDC x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygl5 en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygl6 en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
assert(Bx:B x).
{ destruct B0 as(Rt&W);split;[exact(Res _ Rt)|].
intros q A0;rewrite<-(W q A0);apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct Seed as(_&_&Bt0&Tk);destruct A0 as[Inside|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
destruct(Yhfy outer input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key YcZ YcY YG rv D Seed KeyEnd Hi Bt Bx Low Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(_&By).
refine(Y9s head y mid bs tx msg fence first _ outer log buf Seed ltac:(lia)Bt Dom Byte _ _ By).
- intros;now rewrite(f_equal snd Back:globals mid=globals y).
- intros;now rewrite(f_equal fst Back:memory mid=memory y).
Qed.
End QcCS.
Module QcCT.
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
Import QbXg Qwa Q2k Qno QA1 QbZ Qup Qas QT QU QPO Q5Z QD7 QWF Qap QaG Qtb QaE QQ Qab QjJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcAP QcAJ QcAK QcC4 Qc41 Qbh3 Qb55 QcAH Qaz QaD Qb3.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:YgA head bs tab)(Bs:88<=w2n bs)(Key:w2n(YE bs)+64<=w2n log) (Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Lemma Yhg0(s t:state 64 F)child:YH child ->YNo s t child ->I s ->I t.
Proof.
intros Fr C B0;pose proof C as(Keys&D&B&_).
refine(Y9s head s t bs tx msg fence first region tab log buf Seed ltac:(lia)Bt D B _(Ygkq s t child Fr C)B0).
intros;now rewrite Keys.
Qed.
Lemma Yhg1(s t:state 64 F):w2n msg+176<=w2n packet ->G s ->Live s ->Ycb s t bs tx msg fence first ->YLa s t log ->I s ->I t.
Proof.
intros Fit Gs Ls Pres Pass(Rm&Km).
pose proof(YyX _ _ _ _ _ _ Seed Km)as Em.
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(YhfN s t bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)_ tab buf Ls(proj2(proj1(proj2 Gs)))Order Bs ltac:(lia)Hi Bt Em Rm Pass)as K.
exact(conj(Pres _ Rm)(YJE _ _ _ _ _ _ _ Km K)).
Qed.
Theorem Yhg2(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->I s ->I t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Is.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygkt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygku head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygks h u Mh Restore)as(e&w&E&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
exact(Yhg0 u t child Fr Change(Yhg1 h u Fit Gh Lh Pres Pass(Yhg0 s h child Fr Fee Is))).
Qed.
End Handler.
End QcCT.
Module QcCU.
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
Import Qbh3 QbXh Q8L Qno QA1 Qup Qas QZ QT QU QjO Qcs Qap QaG QaE QQ QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition returned_deposit {F}(s en mid:state 64 F)child message:Prop:=Yl en child 160=panSem.Word(n2w 0) /\ exists d done rv,reached finish_body s(Yh guestFn_create_finish)d/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yj d=Yj en/\ evaluate(Yh guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\Yj mid=Yj done.
Import QcCT QcAJ Qc41 Qaz QaD Qb3.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:YgA head bs tab)(Bs:88<=w2n bs)(Key:w2n(YE bs)+64<=w2n log) (Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Theorem Yhg3(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcH en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcH,en)=(None,mid) ->I en ->returned_deposit s en mid child message \/I mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Ien.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgNZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
exact(Yhg1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt en mid Fit Ge Le Pres Pass Ien). }
destruct(Ygl0 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(Yhg2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Ien).
Qed.
End Prefix.
End QcCU.
Module QcCV.
Import Qc1 Qd4.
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
Import HostMemory.
Import asm.
Import extra.
Import Qbh4 Qno QA1 Qbh0 QbRJ Qdl Qup QbjR Qbgg Qas QZ QT Qcs Qan QaG QaE QQ Qba Qai QJ Qab QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcCS QcCJ QcCU QcAJ Qc41 Qaz.
Theorem Yhg4 input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YgA head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n msg+176<=w2n packet ->w2n tx+72<=w2n address ->Yhfl start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab.
Proof.
intros D start G Live main Map Base Sys Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Seed Bs KeyEnd Hi Bt Fit Addr before s child rec parent prev message rest Bx(J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Path Loc Msg _ M Gs Ls _ en mid Site Frame K Ch Ms Pre Gm Is.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YDC s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgqD s en child rec bs tx msg Fc(YHs s en(Ynq s en Frame)) (YAX s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcA bs tx msg fence first en child)by exact(Yfh bs tx msg fence first s en child Frame Loc).
pose proof(band_state_frame head s en _ _ _ _ _ _ _ _ _ Frame Is)as Ie.
pose proof Stack as(_&_& (empty&Empty) &_).
assert(Ae:YF en child)by(unfold YF;now rewrite Gl).
destruct(Yhg3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs KeyEnd Hi Bt s en mid child message empty(proj1 M)Me Ge Le Fit Before After ltac:(lia)Addr Fc Ae ltac:(now rewrite Gl)Site K Ch Ms Pre Ie)as[Ret|Done];[|exact Done].
exact(Yhfz tab input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Seed KeyEnd Hi Bt Ie Bs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi Ret).
Qed.
End QcCV.
Module QcCW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbl5 Qblb Qbis QbcG Qzk QbSK QmB QbiZ Qbif QbgI Qbiy QbjC Qbj0 Qbj9 Qbj4 QbcC Qbj2 QE5 QbWs QbmU QcE Qas QT Qgp Qan QaF FrameIterationWork QaG Qzs QaE QoL Qfp QtB Qbc Qai QJ Qab QY QN QG Qaz QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcAQ QcAZ QcAJ Qc41 Qaz QaI.
Import ListNotations.
Theorem Yhg5 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb7 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Yfn bs tx msg fence first s ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
intros Seed KeyGap LogBuf EndBuf Old.
exact(Yhcx input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 head region tab buf D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Old LiveRows Fetch Call).
Qed.
Theorem Yhg6 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb7 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yfn bs tx msg fence first x ->YgA head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhdE[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhdE[93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.eq_dec(w2n op)71)as[Hit|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[congruence|contradiction]. }
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yas _ _ _ _ Site)as Clock.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhg5 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yox bs tx msg fence first x en Eq Read)Seed KeyGap LogBuf EndBuf Ia).
change(Yb7(Yj en)tx);rewrite Eq;exact Fields.
Qed.
End QcCW.
Module QcCX.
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
Import QN Qaa QZ Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qey QfB QaR Qat QaJ QI8 QbTG QbBR QaT.
Import ListNotations.
Import BBCopy QmW QbU8 QbTG Qas QT Qco QaF QQ QaH Qac Qai QJ QY QN QG Qae.
Import Qaz QbDq Q4X QcAJ QcAH Qc41 QoZ.
Lemma Yhg7 {F}(s:state 64 F)ev rec l bs tx msg fence first hp region:YcG s ev rec ->Yl s ev 88=panSem.Word l ->Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first region ->Yn s hp ->YHI s ev l hp(fun a=>w2n a+8<=w2n tx \/YfPC s hp bs tx msg region a).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)L Res Lay Hs.
rewrite L in Slot;injection Slot as<-.
pose proof(YfPD s hp bs tx msg fence first region Lay Hs)as Below.
pose proof Lay as(h0&os&fs&wm&Hp&Al&Hi&F1&F2&F3&F4&F5&_).
unfold Yn in Hp,Hs;rewrite Hs in Hp;injection Hp as<-.
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hs|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;assert(B:w2n a+8<=w2n hp)by(destruct A as[LowA|Look];[lia|exact(Below a Look)]).
split;[exact B|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&owns&Rt&O).
destruct A as[LowA|(old&fresh&warm&L1&L2&L3&Gr&A)];[lia|].
destruct(YfHH s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y5i s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y5i s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y5i s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Theorem Yhg8 start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n(YE bs)+64<=w2n tx ->log_ready s bs tx msg fence first ->YgA head bs tab ->w2n buf<=w2n tx ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready Seed EndBuf(Group&Old).
pose proof Group as(hp&os&fs&wm&H&_&_&Bt&_).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yhg7 s ev rec l bs tx msg fence first hp _(proj1(proj1(proj2 X))) (proj2(proj2(proj2 X))) (Ready ev E)Group H)as Storage.
destruct(Ywc s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(YgDR start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- apply(YexI s t bs tx msg fence first hp top _ Group H Pt Al Span Bs Ts Dom Byte).
intros o f w O F0 W G a A;apply Keep;right;exists o,f,w;auto.
- apply(YJE head s t bs tab log buf Old).
intros a A;apply Keep;left.
destruct Seed as(_&_&BaseTab&Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import Qbbe QcAZ FrameIterationWork Qab.
Lemma Yhg9 start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n(YE bs)+64<=w2n tx ->log_ready x bs tx msg fence first ->YgA head bs tab ->w2n buf<=w2n tx ->YhdE[93;160;161;162;163;164]head x y bs tx msg fence first owns tab log buf ->YhdE[93]head x y bs tx msg fence first owns tab log buf.
Proof.
intros main M Base U P Root Path At Time Funding Low Ready Seed EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.le_gt_cases 160(w2n op))as[L|L];[destruct(N.le_gt_cases(w2n op)164)as[R|R]|].
- assert(Rdy:log_ready en bs tx msg fence first).
{ intros ev E l data cap Slot Data Cap Small LowD.
destruct(Ready ev E l data cap Slot Data Cap Small LowD)as(Away&region&Rt&O).
split;[exact Away|exists region;split;[exact(YVh x en bs tx msg fence first region eq_refl Rt)|exact O]]. }
exact(Yhg8 start sys head en u lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo owns tab M Base U P Root Path(reached_trans _ _ _ _ _ _ At Site)Time Funding(conj L R)Fetch Call Low Rdy Seed EndBuf Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other|- *;intuition lia)Call End Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other|- *;intuition lia)Call End Ia).
Qed.
End QcCX.
Module QcCY.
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
Import QaD QcAK QcC4 QcAI QcD Qno Qc41 QA1 QcAH QbZ Qup QbqG Qas QZ Qb3 FrameIterationWork Qa3 Qcj QaE Qbp QaP QQ QaH Qb7 Qac Qab QcF Qdw Qm2 QaR QN Qat Qaz QuJ Qb6m QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yay last ws item ->Yau(YV row)item.
Lemma YhgA {F}(s t:state 64 F)bs tx msg fence first owns buf:Y7 s bs tx msg fence first(band_owns owns bs buf) ->memory t=memory s ->Ye3 t bs(YCW buf).
Proof.
intros(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&O&_&_&G&_)Mem hp items B Ready q I b n Seg.
destruct(Yeww s t bs _ _ _(fun _ _=>ltac:(unfold Yl;now rewrite Mem))B O q I)as(r&Ir&E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R&Apart).
assert(r=q).
{ rewrite<-(YrX s h r R),<-(YrX t hp q(YaQ t hp q(Ready q I))),E.
unfold YEc,YQU,Yl;now rewrite Mem. }
subst r;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\YpH head x bs tab log buf).
Theorem YhgB endrun ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->lower<=clock endrun ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->YgA head bs tab ->YaV head bs tx msg fence first X -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->G x/\L x) -> (forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->I x ->I y) ->YpH head endrun bs tab log buf/\Ye3 endrun bs(YCW buf).
Proof.
intros Mh Run Time Fit Low Key Hi Bt After Addr Seed Tables Ready Step.
assert(Prefix:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->I x).
{ intros x P;induction P as[|a b P IH On Iter];intros Again Lt.
- split;[exact(Ya0 head(Ydf head)bs tx msg fence first eq_refl X(Yzj head bs tx msg fence first X Tables))|intros u _;reflexivity].
- pose proof(evaluate_clock _ _ _ _ Iter)as T;change(clock b<=clock a-1)in T.
exact(Step a b P On Iter Again Lt(IH On ltac:(lia))). }
destruct(Yh3K head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live).
destruct(Prefix x Pr On ltac:(lia))as(Rt&Words).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YzM;[exact Frame|exact Live]).
assert(Rm:Y7 mid bs tx msg fence first X)by exact(Ya0 x mid bs tx msg fence first Frame X Rt).
assert(Km:YpH head mid bs tab log buf)by(change(YpH head(Yj mid)bs tab log buf);rewrite Frame;exact Words).
pose proof(YyX _ _ _ _ _ _ Seed Km)as Em.
pose proof Em as(_&_&Td&Tk).
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit ltac:(lia)After ltac:(lia)Addr Epi)as((_&Pres) &_&_&_&Pass).
assert(Order:w2n tx<=w2n packet+96)by(destruct Rt as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(YhfN mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
assert(Mem:memory endrun=memory ep)by exact(eq_trans(f_equal(@memory _ _)End)(YO6 ep fin Root)).
split.
- intros u H;rewrite Mem,(K u H);exact(Km u H).
- exact(YhgA ep endrun bs tx msg fence first _ buf(Pres X Rm)Mem).
Qed.
End Driver.
End QcCY.
Module QcCZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6p QT Qb1c QaG QawZ QaM QboQ QaH Qai QawY Qd8 Qaf QboR QJ Qck QfF QY QN QG Q1X.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YhgC input ctxt s0 k lower sys after tailfin launch launched child head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->reached Ycj launch driver head ->lower<=clock launch ->exists post,evaluate(preparation,after)=(None,post) /\reached YaA after prepared post/\ lower<=clock post/\(forall a,w2n a<scratchStart ->memory head a=memory post a).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
pose proof(YN _ _ Cs _ _ At)as Ca.
destruct(YhWF after head Ca(reached_trans _ _ _ _ _ _ Visit Head))as(x&Site).
destruct(Ygzp after x Ca Site)as(post&E).
assert(R:reached YaA after prepared post).
{ change(reached(Seq panLang.Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact E].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq panLang.Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq preparation prepared,after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,E in Run.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)as(u&z&Path&V&_&Actual).
assert(u=launch)by exact(Ygzn sys u launch Cs(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ R V))(reached_trans _ _ _ _ _ _ At Visit)).
subst u.
assert(Un:YC QG.entry_call start(lower+1))by(intros p y f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p y f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Root At)as G.
assert(T:lower<=clock post)by(pose proof(Y34 _ _ _ _ V);lia).
destruct(YeFv input ctxt s0 k lower post launch D Un Pn(reached_trans _ _ _ _ _ _ G R)T Path)as(_&Words).
destruct(YeFw input ctxt s0 k lower launch launched child D Un Pn(reached_trans _ _ _ _ _ _ G Visit)Time Active Call)as(en&mid&rv&h&last&out&Entry&In&Init&H&From&Drive&End&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as L.
assert(h=head)by exact(YYb sys h head Cs(reached_trans _ _ _ _ _ _ L H)(reached_trans _ _ _ _ _ _ L Head)).
subst h;exists post;split;[exact E|split;[exact R|split;[exact T|]]].
intros a A;exact(eq_trans(Saved Quiet a A)(Words a A)).
Qed.
End QcCZ.
Module QcCa.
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
Import Qb8I QcAI QcAH Qbm QZ Qaa QcF QaR QN Qat QaT QuJ Qb6m QcC Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YhgD {F}(s:state 64 F)bs buf:=forall t:state 64 F,(forall x,w2n x<scratchStart ->memory t x=memory s x) ->Ye3 t bs(YCW buf).
Lemma YhgE {F}(s:state 64 F)bs tx msg fence first owns buf:Y7 s bs tx msg fence first(band_owns owns bs buf) ->YhgD s bs buf.
Proof.
intros(h&os&fs&ws&_&_&Lim&Bf&Tf&Fm&Mf&Top&_&_&O&_&_&G&_)t Mem hp items B Ready q I b n Seg.
change(w2n Yy)with scratchStart in Lim.
assert(Same:forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)).
{ intros spec J;pose proof(Yewv spec J).
unfold Yl;apply Mem;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Yeww s t bs _ _ _ Same B O q I)as(r&Ir&E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R&Apart).
assert(Hi:w2n(Yo r)+88<=w2n Yy).
{ destruct R as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((HR&NR&OR) &_) &_);lia. }
assert(q=r).
{ rewrite<-(YrX t hp q(YaQ t hp q(Ready q I))),<-E.
rewrite(YezH s t 0 Yy(Yo r)ltac:(lia)Hi).
- exact(YrX s h r R).
- intros x _ L;change(w2n Yy)with scratchStart in L;apply Mem;lia. }
subst q;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcCa.
Module QcCb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcAK QcCZ QcCa Qc41 QcAH QT Qaa QaG QaH Qai Qd8 QJ Qab Qck QfF QN QG Qaz QuJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhgF input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->reached Ycj launch driver head ->lower<=clock launch ->Yj tailfin=Yj endrun ->w2n(YE bs)<=w2n buf ->w2n buf<=scratchStart ->YgA after bs tab -> (forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->YpH after post bs tab log buf/\YhgD post bs buf) -> (YgA head bs tab ->Ye3 head bs(YCW buf) ->YpH head endrun bs tab log buf/\Ye3 endrun bs(YCW buf)) ->YpH after tailfin bs tab log buf/\Ye3 tailfin bs(YCW buf).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time Back Key Hi Seed Prep Drive.
destruct(YhgC input ctxt s0 k lower sys after tailfin launch launched child head D U P Root At Run Visit Call Active Quiet Head Time)as(post&E&R&T&Keep).
destruct(Prep post E T)as(K&S).
assert(H:YpH after head bs tab log buf).
{ apply(YJE after post head bs tab log buf K).
destruct Seed as(_&_&Bt&Tk).
intros x W;apply Keep;destruct W as[A|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt buf);lia);lia. }
pose proof(S head Keep)as Snap.
destruct(Drive(YyX _ _ _ _ _ _ Seed H)Snap)as(End&Rows).
change(YpH after(Yj tailfin)bs tab log buf/\Ye3(Yj tailfin)bs(YCW buf)).
rewrite Back;exact(conj(YJE after head endrun bs tab log buf H End)Rows).
Qed.
End QcCb.
Module QcCc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaYa QeO Qy4 Qcx Qc7 QT Qag QU Qaw Qah QaL QaRU QQ QNt QEv Qai QbO QJ QaU QBM Qab QaS QhU QyI Qbj QAo QN QG Qaz QaT QfM QjP Qae Qeg Qa0 Q6s.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem YhgG input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya6 st bs pl rows n bo arr tx log builder/\ Ya sys(strlit "target")target/\Yn sys tx/\(112<=w2n tx ->block_prefix_frame sys st tx) /\ (exists ct lim,Yt6 st tx ct lim/\w2n tx+72<=w2n ct/\YaJ(w2n lim)(globals st)) /\ exists result,Yj result=Yj last/\Yd6L sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
destruct(Yd6M input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M(Yaa _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycuf _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya6 second bs pl rows n bo arr tx log builder)by(change(Ya6(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd6J second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydh second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yn second hp).
{ change(Yn(Yj second)hp);now rewrite Entry. }
pose proof(Ycuq start sys mid mark after second st target lower owner hp M(Yaa _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
pose proof SecondOwner as Ts2;pose proof SecondHeap as Hp2.
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct&limit&Row&Gap&Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yao(strlit "ts")setter_member(proj1(YcRv _(or_introl eq_refl))) (Yep 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YCS st owner ct limit code_row).
{ apply(YcbF second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold YlI;lia|change(Yan(Yj second)owner 8 src);rewrite Entry;exact Src|change(YJV(Yj second)frontier src 20 24);rewrite Entry;exact Live|change(YCS(Yj second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaJ(w2n limit)(globals st)).
{ apply(Ycui(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
pose proof Gs as(h0&os&fs&_&_&_&_&_&_&T0&_).
rewrite SecondOwner in T0;injection T0 as<-.
split;[exact Target|split;[exact(proj1 Old)|split;[exact(proj2 Old)|split]]].
- exists ct,limit;split;[exact(conj TsS Rs)|split;[lia|exact Credit]].
- exists result;exact(conj Final Cont).
Qed.
End QcCc.
Module QcCd.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import QcH Qc41 QcAH Qbm QZ QT QU Qaa QQ Qbi QcF QhN QN Qau Qat QhP Qaz QaT QuJ Qb6m Qae QbE QcC Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YhgH {F}(s t:state 64 F)hp(owns:word 64->N->Prop)bs tab log buf pre r key value ret:List.Forall2(YaU s bs)block_rows pre ->YaU s bs YaL r ->Yeq s hp owns(pre++[r]) ->List.NoDup(map Yo(pre++[r])) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->owns bs 80 ->YgA s bs tab ->Ye3 s bs(YCW buf) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n hp -> (forall cell,YcI key(Yaw r)cell ->exists b n,owns b n/\YD b n cell) ->w2n key+Yaw r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YpH s t bs tab log buf/\Ye3 t bs(YCW buf).
Proof.
intros Pre R Gr ND Bounds Bs Seed R0 Key Log End Query Fit Ptr Al Hi M T K V Run.
pose proof Seed as(Slot&_&Bt&Tk).
destruct(Bounds _ _ Bs)as(L&_&H).
pose proof(w2n_lt hp)as Cap.
pose proof(Yhca buf ltac:(lia))as Eq.
assert(Bind:List.Forall2(YaU s bs)(block_rows++[YaL])(pre++[r])).
{ apply List.Forall2_app;[exact Pre|constructor;[exact R|constructor]]. }
pose proof(R0 hp _ Bind(fun q I=>proj1(proj1 Gr q I)))as Gap.
set(X:=YOr owns(YE bs)(YCW buf)).
assert(Bx:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|[-> ->]];[exact(Bounds b n O)|unfold Yds;lia]. }
destruct(Ycy7 s t hp X pre r[]key value ret(Yei2 s hp _ _ _ _ Gr Gap)ND Bx ltac:(intros a Q;destruct(Query a Q)as(b&n&O&C);exists b,n;split;[left;left;exact O|exact C])Fit Ptr Al Hi M T K V Run)as(top&arrays&_&_&_&Gt&Keep).
split.
- intros a[Inside|[Handle|Root]].
+apply(Keep(YE bs)(Yds(YE bs)(YCW buf))); [left;right;auto|unfold YD,Yds;lia].
+subst a;apply(Keep bs 80);[left;left;exact Bs|unfold YD;rewrite Yq by lia;lia].
+destruct(Ybv s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&P& ((_&Q) &_)).
change(Yl s bs 32=Word(Yo q))in Q.
rewrite Slot in Q;injection Q as A.
subst a;apply(Keep tab 88).
*right;exists q;split;[rewrite P,List.app_nil_r;apply in_elt|left;auto].
*unfold YD;rewrite Yq by lia;lia.
- assert(Same:forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)).
{ intros spec In;pose proof(Yewv spec In)as O.
unfold Yl;apply(Keep bs 80);[left;left;exact Bs|].
unfold YD;rewrite Yq by lia;lia. }
intros h xs BindT Ready q I c k Seg.
destruct(Yeww s t bs _ xs _ Same BindT Bind q I)as(i&Ii&Ai).
assert(Member:exists m,List.In m(pre++[Yd7 r arrays]) /\Yo m=Yo q).
{ apply in_app_or in Ii as[Ip|[<-|[]]].
- exists i;split;[apply in_or_app;left;exact Ip|exact Ai].
- exists(Yd7 r arrays);split;[apply in_or_app;right;left;reflexivity|exact Ai]. }
destruct Member as(m&Im&Am).
destruct(proj1 Gt m Im)as(Rm&Apart).
assert(E:q=m)by exact(Yba t h top q m(YaQ t h q(Ready q I)) (YaQ t top m Rm)(eq_sym Am)).
subst q;exact(Apart _ _ c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcCd.
Module QcCe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcx QcCd Qc41 QcAH Qbm QT QU Qrz Qc2 QQ Qwo Qbi QbO Qab QN Qat Qaz QuJ Qae QbE.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma YhgI {F}(s t:state 64 F)bs pl rows n bo arr tx ownerLog builder addr ret tab log buf:mapped s ->Ya6 s bs pl rows n bo arr tx ownerLog builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YgA s bs tab ->Ye3 s bs(YCW buf) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ya6 t bs pl rows n bo arr tx ownerLog builder/\ YpH s t bs tab log buf/\Ye3 t bs(YCW buf).
Proof.
intros M G Low High Addr Run Seed R0 Key Log End.
split;[exact(proj1(Yd40 s t bs pl rows n bo arr tx ownerLog builder addr ret M G Low High Addr Run))|].
destruct G as(hp&old&fresh&H&Al&Max&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last& ->).
inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
destruct(Yp7 s t bs(Yo r)ret(proj1 M)Bs(proj1 Br)Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
set(X:=YdP(YbE bs pl rows n ownerLog bo arr builder tx)tx).
assert(Sub:Yeq s hp X(pre++[r])).
{ split.
- intros q I;exact(proj1 Gr q(in_or_app _ _ _(or_introl I))).
- intros q p I J;exact(proj2 Gr q p(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
assert(Bx:X bs 80)by(left;left;auto).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(proj1(proj2 Br))as W;change(Yaw r=20)in W.
assert(Call:forall x:state 64 F,Yj x=Yj s ->Ya x(strlit "t")(Yo r) ->Ya x(strlit "key")addr ->Ya x(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return rv),fin) ->YpH x fin bs tab log buf/\Ye3 fin bs(YCW buf)).
{ intros x E A B C D.
refine(YhgH x fin hp X bs tab log buf pre r addr(n2w 1)rv _ _ _ Unique Bounds Bx _ _ Key Log ltac:(lia)_ ltac:(rewrite W;lia)_ Al Max _ A B C D).
- change(List.Forall2(YaU(Yj x)bs)block_rows pre);rewrite E;exact Pre.
- change(YaU(Yj x)bs YaL r);rewrite E;exact Br.
- change(Yeq(Yj x)hp X(pre++[r]));rewrite E;exact Sub.
- change(YgA(Yj x)bs tab);rewrite E;exact Seed.
- change(Ye3(Yj x)bs(YCW buf));rewrite E;exact R0.
- rewrite W;exact(Yzg bs pl rows n ownerLog bo arr builder tx addr 20 Low High Fit).
- change(Yn(Yj x)hp);rewrite E;exact H.
- change(mapped(Yj x));rewrite E;exact M. }
destruct(Call en Entry T K V Body)as(Fr&R).
split.
- intros a P;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Fr a P).
- change(Ye3(Yj t)bs(YCW buf));rewrite Exit;exact R.
Qed.
End QcCe.
Module QcCf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcx Qbpq Qc41 QcAH Qc7 Qbm Qdq Qan Qaa Qc2 Qah QQ Qc1 Qai QbO Qaf QJ QN Qau Qat QG Qaz QuJ Qa9 QdY QbE QhW Qh9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
  Theorem YhgJ input ctxt s0 k en last lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx ownerLog builder ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YgA en bs tab ->Ye3 en bs(YCW buf) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YpH en last bs tab log buf/\Ye3 last bs(YCW buf).
Proof.
intros D start At Nib lo L U P Inv Run Time Seed R0 Key Log Btx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct Inv as(hp&os&fs&Hp&Al&Hi&BsFit&TxFit&Bg&Tg&Br&Tr&ND&Gr&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(w2n_lt hp)as Cap.
split.
- destruct Seed as(_&_&Bt&Tk).
intros x P0;apply Old;destruct P0 as[A|[-> | -> ]];try rewrite Yq by lia;lia.
- set(X:=YdP(YbE bs pl rows n ownerLog bo arr builder tx)tx).
assert(Prefix:X(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
assert(Gt:Yeq last hp X(os++fs)).
{ apply(YyO en last hp hp X _ Gr(N.le_refl _)Dom Byte).
intros r b len x I S Cell.
destruct(proj1 Gr r I)as((V&Wd&Wide&Live) &Apart).
destruct(Yh1 en hp _ _ _ _ Live V Wide _ _ S)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix S)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
unfold YD in Cell;apply Old;lia. }
refine(rows_transfer_same_old en last hp hp bs _ os Br _(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))) (fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))R0).
apply(transfer_table_bindings en last bs _ _ 80 ltac:(lia));[|split;[exact Dom|]|exact Br].
+intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Ir)|reflexivity].
+intros x Cx;apply Old;unfold YD in Cx;lia.
Qed.
End QcCf.
Module QcCg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcx QaiF QcAK QcCe QcCf Qc41 QcAH Qc7 QT Qag QU Qaw Qan Qah QQ Qc1 Qac Qai QvK Qkt Qaf QJ QaU Qab Qa5 QY QN QG Qaz QuJ Qjp.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx ownerLog builder target rv tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 st bs pl rows n bo arr tx ownerLog builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya sys(strlit "target")target ->YgA st bs tab ->Ye3 st bs(YCW buf) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YpH st last bs tab log buf/\Ye3 last bs(YCW buf).
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target Seed R0 B Log Bt.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(YpH st(Yj last)bs tab log buf/\Ye3(Yj last)bs(YCW buf)).
rewrite Eq;exact(conj(fun a _=>eq_refl)R0).
- assert(MarkG:Ya6 en bs pl rows n bo arr tx ownerLog builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx ownerLog builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(S0:YgA en bs tab)by(change(YgA(Yj en)bs tab);rewrite Entry;exact Seed).
assert(B0:Ye3 en bs(YCW buf))by(change(Ye3(Yj en)bs(YCW buf));rewrite Entry;exact R0).
destruct(YhgI en fin bs pl rows n bo arr tx ownerLog builder target v tab log buf Me MarkG Low High Key Mark S0 B0 B Log Bt)as(Fin&Kept&R1).
assert(Gw:Ya6 before bs pl rows n bo arr tx ownerLog builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx ownerLog builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y6U start sys target M(Yaa _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yaf _ _(proj1 nibble_key_checked)YEb post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
pose proof(YyX _ _ _ _ _ _ S0 Kept)as S1.
assert(S2:YgA before bs tab)by(change(YgA(Yj before)bs tab);rewrite Next;exact S1).
assert(R2:Ye3 before bs(YCW buf))by(change(Ye3(Yj before)bs(YCW buf));rewrite Next;exact R1).
destruct(YhgJ input ctxt s0 k before done_ lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv D(reached_trans _ _ _ _ _ _ Sys AtW)N ltac:(lia)U P Gw Read ltac:(lia)S2 R2 B Log Bt)as(W&R3).
split.
+intros a P0;change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite(W a P0).
change(memory(Yj before)a=memory(Yj st)a);rewrite Next,<-Entry;exact(Kept a P0).
+change(Ye3(Yj last)bs(YCW buf));rewrite Exit;exact R3.
Qed.
End QcCg.
Module QcCh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qaz Qaa Qc41 QcAH QjP Qt5 QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhgK {F}(s t:state 64 F)bs tab log buf hp:sourceBase<=w2n bs ->YgA s bs tab ->88<=w2n log ->w2n(YE bs)<=w2n buf ->w2n buf<=w2n hp ->block_prefix_frame s t hp ->YpH s t bs tab log buf.
Proof.
intros Low(_&_&Bt&Tk)L K B(_&_&_&Keep)a P.
change sourceBase with 2701131776 in Low.
pose proof(w2n_lt hp).
apply Keep;destruct P as[A|[-> | -> ]];try rewrite Yq by lia;lia.
Qed.
End QcCh.
Module QcCi.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import Qb8I QcAH Qbm QZ Qaa QgT Qbi QcF QN Qau Qat Qaz QaT QuJ Qei Qb6m QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YhgL {F}(s:state 64 F)bs:=forall spec,List.In spec(block_rows++[YaL]) ->exists h,Yl s bs(record_offset spec)=Word h/\w2n bs+80<=w2n h/\w2n h+88<=w2n(YE bs).
Lemma YhgM {F}(s:state 64 F)bs:YsL s bs ->YhgL s bs.
Proof.
intros(L&_&Ordered)spec I.
destruct(YcRs s bs _ _ _ spec I Ordered)as(h&stop&A& ((_&Slot) &Size&_) &B).
exists h;split;[exact Slot|lia].
Qed.
Lemma YhgN {F}(s t:state 64 F)bs:w2n bs+80<=w2n(YE bs) ->YhgL s bs -> (forall x,YD bs 80 x ->memory t x=memory s x) ->YhgL t bs.
Proof.
intros B H W spec I;destruct(H spec I)as(h&Slot&Range).
exists h;split;[|exact Range].
unfold Yl in*;rewrite W;[exact Slot|].
pose proof(Yewv spec I);unfold YD.
rewrite Yq by(pose proof(w2n_lt(YE bs));lia);lia.
Qed.
Lemma YhgO {F}(s:state 64 F)bs specs items:YhgL s bs ->List.Forall2(YaU s bs)specs items -> (forall q,List.In q specs ->List.In q(block_rows++[YaL])) ->forall m,List.In m items ->w2n bs+80<=w2n(Yo m) /\w2n(Yo m)+88<=w2n(YE bs).
Proof.
intros H P;induction P as[|q r qs rs B P IH];intros Sub m Im;[contradiction|].
destruct Im as[<-|J].
- destruct(H q(Sub _(or_introl eq_refl)))as(h&Slot&Size).
rewrite(proj2(proj1 B))in Slot;injection Slot as<-;exact Size.
- apply IH;[intros i I;apply Sub;right;exact I|exact J].
Qed.
Theorem YhgP {F}(s t:state 64 F)bs buf hp items:w2n bs+80<=w2n(YE bs) ->YhgL s bs ->Ye3 s bs(YCW buf) ->List.Forall2(YaU s bs)(block_rows++[YaL])items -> (forall q,List.In q items ->YaB s hp q) -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n(YE bs) ->memory t x=memory s x) ->YhgL t bs/\Ye3 t bs(YCW buf).
Proof.
intros B H R Br Ready W;split.
- apply(YhgN s t bs B H);intros x C;unfold YD in C;apply W;lia.
- intros h xs Bt Rt q I c k Seg.
assert(Same:forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)).
{ intros spec J;pose proof(Yewv spec J).
unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt(YE bs));lia);lia. }
destruct(Yeww s t bs _ xs items Same Bt Br q I)as(m&Im&Addr).
destruct(YhgO s bs _ _ H Br(fun _ i=>i)m Im)as(A&C).
assert(E:q=m).
{ rewrite<-(YrX t h q(YaQ t h q(Rt q I))),<-Addr.
rewrite(YezH s t(w2n bs)(YE bs)(Yo m)ltac:(lia)C W).
exact(YrX s hp m(YaQ s hp m(Ready m Im))). }
subst q;exact(R hp items Br Ready m Im c k Seg).
Qed.
End QcCi.
Module QcCj.
Import Qas QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import Qc2 QbO Qcx QhW Qh9 Qc7 QmA.
Import alignment.
Import Qwo Qkt.
Theorem YhgQ input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv b len a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->w2n bs<=w2n a ->memory last a=memory st a.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Owned Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yj last)a=memory st a);now rewrite Eq.
- assert(MarkG:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd40 en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(Ycvk input ctxt s0 k sys after_block_read before D Sys AtW)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
destruct(Bounds _ _ Owned)as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ a=memory before a).
{ apply(YkW before done_ a rv(YN _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D Root Hp Hi ltac:(unfold YD in Cell;lia)Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)). }
change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yj before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept b len a Owned Cell);change(memory(Yj en)a=memory st a);now rewrite Entry.
Qed.
End QcCj.
Module QcCk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcx Qc7 QT QU Qah QQ Qai QbO QJ Qab QAo QN QG Qaz QaT Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import QcCc QcCg QcCh Qc41 QcAH QcAK QuJ QJc QgT Qan.
Local Opaque Yi.
Import QfM QaS Qc3M Qcw Q62 Qei Qaf Qcq QaL Qde Qbm QcCi QcCj.
Definition YhgR {F}(s:state 64 F)bs(buf:word 64):=YhgL s bs/\exists tx ct lim,w2n buf<=w2n tx/\w2n tx+72<=w2n ct/\Yt6 s tx ct lim/\ YaJ(w2n lim)(globals s) /\ exists pl rows n bo arr j builder,Ya6 s bs pl rows n bo arr tx j builder.
Theorem YhgS log buf tab out input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->YsL sys bs ->YgA sys bs tab ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord out) ->w2n out+88<=w2n buf ->w2n(YE bs)<=w2n out ->exists result target,Ya sys(strlit "target")target/\YpH sys result bs tab log buf/\ Ye3 result bs(YCW buf) /\YhgR result bs buf/\Yd6L sys result fin target ret.
Proof.
intros D start Sys U P Time Run Low Bs Prep Init Seed Sp Key L Buf Name OldOut OutKey.
destruct(YhgG input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Low Bs Prep)as(st&last&rv&target&tx&j&builder&Site&Read&Cut&Addr&Order&Lo&Hi&Group&Target&Tx&Prefix& (ct&lim&Code&Gap&Credit) &result&Exit&Next).
destruct Prep as(h&jl&base&b&items&H&_&B&_&_&Bound&_).
rewrite Buf in B;injection B as<-.
unfold Yn in H,Tx;rewrite Tx in H;injection H as<-.
pose proof Seed as(_&_&Bt&Tk).
specialize(Prefix ltac:(lia)).
pose proof(YhgK sys st bs tab log buf tx Low Seed ltac:(lia)ltac:(lia)ltac:(lia)Prefix)as W.
destruct Prefix as(_&Dom&_&Old).
assert(I:YsL st bs).
{ apply(Ycm8 sys st bs Init Dom).
intros x A C;apply Old;lia. }
destruct(band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv tab log buf D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time)Target(YyX _ _ _ _ _ _ Seed W) (YewO st bs _ _ Low I(N.le_refl _))Key L ltac:(lia))as(Keep&Rows).
pose proof(Yd6R input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time))as G.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yie block_lookup_tail st last(w2n lim)rv(YN _ _(YN _ _(proj1 M)_ _ Sys)_ _ Site)eq_refl eq_refl eq_refl Credit Read)as Limit.
destruct(YhQf input ctxt s0 k sys st last lower out 24 target tx ct lim rv D Sys Site U P ltac:(rewrite Run;exact Time)Name ltac:(lia)ltac:(lia)Gap Credit Code Addr Read)as(Rlast&_).
{ intros en Visit Frame Input;left.
destruct I as(_&_&Ordered).
destruct(YcRs st bs _ _(block_rows++[YaL])YaL ltac:(apply in_or_app;right;left;reflexivity)Ordered)as(br&frontier&_& (Slot&_&Empty) &Top).
destruct Group as(h&os&fs&_&_&_&_&_&Bst&_).
exists bs,br,frontier.
split;[change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bst|].
change(Yan(Yj en)bs 72 br/\YBI(Yj en)frontier br 20 24 YBT/\w2n frontier<=w2n out).
rewrite Frame;exact(conj Slot(conj Empty(N.le_trans _ _ _ Top OutKey))). }
exists result,target;split;[exact Target|split;[|split;[|split;[|exact Next]]]].
- change(YpH sys(Yj result)bs tab log buf);rewrite Exit;exact(YJE _ _ _ _ _ _ _ W Keep).
- change(Ye3(Yj result)bs(YCW buf));rewrite Exit;exact Rows.
- change(YhgR(Yj result)bs buf);rewrite Exit.
split.
{ apply(YhgN st(Yj last)bs ltac:(lia) (YhgM st bs I)).
intros x Cx;exact(YhgQ input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv bs 80 x D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time) (or_introl(or_introl(conj eq_refl eq_refl)))Cx(proj1 Cx)). }
exists tx,ct,lim;split;[lia|split;[exact Gap|split;[exact Rlast|split;[exact Limit|]]]].
exists pl,rows,n,bo,arr,j,builder;exact G.
Qed.
End QcCk.
Module QcCl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qah QQ Qai QJ Qab QAo QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc41 QcAH QuJ QgT.
Local Opaque Yi.
Import Qac QcCk QbSi QkP QSa Qd5 Qc42 Qb8X Qb8 Qb5X Qt5.
Theorem YhgT input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Yvc Yk2 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8v sys bo arr pl rows n bs cell ->YsL sys bs ->YgA sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->exists result target,Ya sys(strlit "target")target/\YpH sys result bs tab log buf/\ Ye3 result bs(YCW buf) /\YhgR result bs buf/\Yd6L sys result fin target ret.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yezn input ctxt s0 k sys lower D Sys Cut U P)as(b2&first&owner&p&rs&n0&o&a&lo&buf2&hp&At2&First&Same&Which&Low&Bs&Prepared&Front&_).
pose proof(YeT start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first|exfalso;exact(YhSM b first sys(path_mapped _ _ _ _ M At)Entry First Later)].
destruct Pair as((B&_) & (idx&h&key&j&hdr&t0&_&_&J0&_&_&_&LogEnd&BA& (Name&_) &_) &_).
rewrite B in Bs;injection Bs as<-.
rewrite J in J0;injection J0 as<-.
destruct Geo as[Buf _ _ Bound _ _ _].
pose proof(YgAy input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
exact(YhgS log buf tab bo input ctxt s0 k sys fin lower bs p rs n0 o a ret D Sys U P Time Run Low B Prepared Init Seed Front Key ltac:(lia)Buf Name ltac:(lia)ltac:(lia)).
Qed.
End QcCl.
Module QcCm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg.
Theorem YhgU {F}(s t:state 64 F)owner tab stop buf ret a:mapped s ->Yt6 s owner tab stop ->w2n owner+72<=w2n tab ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) -> (w2n a+8<=w2n tab \/w2n tab+(w2n stop-w2n tab)<=w2n a) ->memory t a=memory s a.
Proof.
intros M R Gap Buf Floor Run Outside KeyTab.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcbK _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcbM entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(_&Keep)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Yt6 u owner tab stop)in Rz;destruct Rz as(Ts&Row).
pose proof(Ycv9 u mid code_row "k" owner tab stop key Mu Ts Row Key Write)as Fr.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun pair=>fst pair a)All:memory t a=memory mid a).
rewrite(Fr a KeyTab).
change(memory z a=memory s a);rewrite(Keep a Outside);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QcCm.
Module QcCn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLM.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import QhA QT QU Qdc QaQ Qef Qbe QgV QJ Qab Qow QiB QbU QJZ QLT QLE QkO QbX QtK QEM Qap Qx4 QpM Qs9 QEg.
Import QIQ ProtectedGlobal QBf.
Import Qke LowCells QKU.
Import QLq Qvw QMj QfS Qas QLA QFD QdO QEC QaT Qby Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Open Scope N_scope.
Theorem YhgV {F}(x y:state 64 F)lo floor rv:88<=w2n lo ->YH9 x lo floor x ->evaluate(YeNh,x)=(Some(panSem.Return rv),y) ->exists c q z msg,q=YbgA/\reached YeNh x q c/\YH9 x lo floor c/\ evaluate(q,c)=(Some(panSem.Return rv),z) /\Yj y=Yj z/\Ya c(strlit "m")msg/\w2n floor<=w2n msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root YeNh x)as At.
assert(Fy:Yj y=Yj y)by reflexivity.
unfold YeNh in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YH9 x lo floor ?c,Fy:Yj y=Yj ?zz,Wm:Ya ?c(strlit "m")?mm|- _=>exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|split;[exact Wm|lia]]]]]]end.
Qed.
End QcCn.
Module QcCo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcCi Qc41 QcAH QT Qaa QQ QJ QkI Qab QN Qaz QuJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Opaque Yi.
Import QU QcCn QLM Qd7 QBu QaS.
Definition YhgW {F}(s:state 64 F)bs buf:=forall t:state 64 F,(forall x,w2n bs<=w2n x ->w2n x+8<=w2n(YE bs) ->memory t x=memory s x) ->YhgL t bs/\Ye3 t bs(YCW buf).
Lemma YhgX {F}(sys ready last:state 64 F)bs tab log buf rv:mapped ready ->88<=w2n bs ->YgA sys bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->YaJ(w2n buf)(globals ready) ->YpH sys ready bs tab log buf ->YhgW ready bs buf ->evaluate(Yml,ready)=(Some(panSem.Return rv),last) ->exists c z msg,reached Yml ready Yh5 c/\Ya c(strlit "m")msg/\ evaluate(Yh5,c)=(Some(panSem.Return rv),z) /\Yj last=Yj z/\ w2n buf<=w2n msg/\YaJ(w2n buf)(globals c) /\YpH sys c bs tab log buf/\YhgW c bs buf.
Proof.
intros M Low Seed L B Floor Prefix Rows Tail.
assert(I:YH9 ready bs buf ready)by(exact(conj M(conj eq_refl(conj(fun a _ _=>eq_refl)Floor)))).
destruct(YhgV ready last bs buf rv Low I Tail)as(c&q&z&msg& -> &At& (_&_&Cells&Heap) &Run&Exit&Name&MsgFloor).
rewrite(proj1 actual_system_out_bind)in At,Run.
exists c,z,msg;split;[exact At|split;[exact Name|split;[exact Run|split;[exact Exit|split;[exact MsgFloor|split;[exact Heap|split]]]]]].
- apply(YJE sys ready c bs tab log buf Prefix).
destruct Seed as(_&_&Bt&Tk).
intros x P;pose proof(w2n_lt buf);apply Cells;destruct P as[A|[-> | -> ]];try rewrite Yq by lia;lia.
- intros t W;apply Rows;intros x A C;rewrite(W x A C);apply Cells;lia.
Qed.
End QcCo.
Module QcCp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcCi QcCk Qc41 QcAH QZ QT Qag QP8 QcCm QH7 Qaa Qah Qa6 Qcd QQ Qac QJ QkI Qab QAo QN QG Qaz QfM QuJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Opaque Yi.
Import QcCo Qcw QaS.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhgY input ctxt s0 k sys result fin bs tab log buf target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->YgA sys bs tab ->YpH sys result bs tab log buf ->Ye3 result bs(YCW buf) ->YhgR result bs buf ->Yd6L sys result fin target ret ->exists ready last,reached body sys Yml ready/\evaluate(Yml,ready)=(Some(panSem.Return ret),last) /\ Yj fin=Yj last/\clock fin=clock last/\ YpH sys ready bs tab log buf/\YaJ(w2n buf)(globals ready) /\YhgW ready bs buf.
Proof.
intros D start Sys Bs L B Seed Prefix R0(Headers&tx&ct&lim&Fit&Gap&Row& (hp&H&Bound&Cap) &pl&rows&n&bo&arr&j&builder&Group) (lookup&codefin&cv&At&Code&_& (ready&last&Visit&Eq&Tail&Frame&Clock) &Carry).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys At)as(owner&G&Sk).
destruct location_keys_checked as(_&_&CBs&_).
rewrite(proj2(Yaf _ _ CBs _ _ _ _(proj1 Ms) (eq_refl:keeps_key(strlit "bs")YdE body=true)At)),Bs in G;injection G as<-.
destruct(Carry hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Size.
pose proof Seed as(_&_&Bt&Tk).
assert(Look:Yt6 lookup tx ct lim).
{ apply(YcbJ result lookup tx ct lim Row Ts Dom);unfold Yl.
- apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros i Sm;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall a,w2n a+8<=w2n buf -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory ready a=memory result a).
{ intros a A Apart.
change(memory(Yj ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a).
rewrite(YhgU lookup codefin tx ct lim(YE bs)cv a(path_mapped _ _ _ _ Ms At)Look Gap Sk ltac:(lia)Code Apart ltac:(left;lia)).
apply Cells;lia. }
exists ready,last;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- apply(YJE sys result ready bs tab log buf Prefix).
intros x P;pose proof(w2n_lt hp);apply Keep;destruct P as[A|[-> | -> ]];try rewrite Yq by lia;lia.
- split.
+change(YaJ(w2n buf)(globals(Yj ready)));rewrite Eq.
refine(Yie(Yh guestFn_get_code)lookup codefin(w2n buf)cv(proj1(path_mapped _ _ _ _ Ms At))eq_refl eq_refl eq_refl _ Code).
exists next;split;[exact New|lia].
+intros t Stable.
destruct Group as(h&os&fs&_&_&_&_&_&_&_&Br&_&_&Gr&_).
apply(YhgP result t bs buf h os ltac:(lia)Headers R0 Br).
*intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))).
*intros x A C;rewrite(Stable x A C);apply Keep;lia.
Qed.
End QcCp.
Module QcCq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb9 QDF Qas QZ QT QU Qgi Qaw Qb3 QKL Qaa Qah QQ QcZ Qd7 Qof Qac Qai Qb5X Qbr5 QbX Qaf QboR QJ QaU QLa Qqs Qfv QfF QY QN QG QBu Qby QYM Qb5J Qbr0 Qbr2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem YhgZ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->forall c actual m,reached body sys Yh5 c ->Ya c(strlit "m")m ->reached body sys YaA actual ->forall x,w2n x+8<=w2n m ->memory actual x=memory c x.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh4I input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros c actual m Csite Mc Here.
assert(Cs:code sys=Yi)by exact(YN _ _(proj1 M)_ _ At).
assert(c=call)by exact(Yedf sys c call Cs Csite CallSite);subst c.
unfold Ya in Mc;rewrite Msg in Mc;injection Mc as<-.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh4K wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(Yest call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh4O input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence) (Yai owns packet top)address D Un Pn(fun b len Own=>or_introl Own) (reached_trans _ _ _ _ _ _ At Psite)Name Empty Reservation Recipients Pc Preserved Body BodyTime)as(after&tailfin&_&TailAt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Below).
assert(actual=after)by(eapply YQe;[exact Cs|eapply reached_trans;[exact Here|apply YrU]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(YrU after)))]).
subst actual;intros x End;rewrite(Below x End);exact(table_older_words _ _ _ _ Prefix x ltac:(lia)).
Qed.
End QcCq.
Module QcCr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qah QQ Qai QJ Qab QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc41 QcAH QgT.
Local Opaque Yi.
Import Qac QbSi QSa Qd5 Qb8 Qb5X Qt5 QcCl QcCp QcCo Qd7 QaS QY.
Theorem Yhga input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Yvc Yk2 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8v sys bo arr pl rows n bs cell ->YsL sys bs ->YgA sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->exists c z msg,reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 c/\ Ya c(strlit "m")msg/\evaluate(Yh5,c)=(Some(panSem.Return ret),z) /\ w2n buf<=w2n msg/\YaJ(w2n buf)(globals c) /\YpH sys c bs tab log buf/\YhgW c bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
destruct(YhgT input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret D At Entry Sys U P Time Run Pair Init Seed J Geo)as(result&target&_&Prefix&R0&Tables&Cont).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Pair as((B&_&PL&Base&Width&_) & (idx&h&key&j&hdr&t0&_&_&J0&_&_&_&LogEnd&BA&_) &_).
rewrite J in J0;injection J0 as<-.
destruct Geo as[_ _ _ Bound _ _ _].
pose proof(YgAy input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
assert(L:w2n log<=w2n buf)by lia.
destruct(YhgY input ctxt s0 k sys result fin bs tab log buf target ret D Sys B Key L Seed Prefix R0 Tables Cont)as(ready&last&Visit&Tail&Frame&Clock&Through&H&Snap).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Visit)as Mr.
change sourceBase with 2701131776 in Base.
destruct(YhgX sys ready last bs tab log buf ret Mr ltac:(lia)Seed Key L H Through Snap Tail)as(c&z&msg&Path&Name&Route&_&End).
exists c,z,msg;exact(conj(reached_trans _ _ _ _ _ _ Visit Path)(conj Name(conj Route End))).
Qed.
End QcCr.
Module QcCs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qai QJ Qab QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc41 QcAH QgT.
Local Opaque Yi.
Import QSa Qd5 Qb8 Qb5X Qt5 QcCo QcCq QcCr Q4Z QfF Qaa.
Theorem Yhgb after input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Yvc Yk2 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8v sys bo arr pl rows n bs cell ->YsL sys bs ->YgA sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->w2n cell+8<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->YpH sys after bs tab log buf/\YhgW after bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo Cell Here.
destruct(Yhga input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret D At Entry Sys U P Time Run Pair Init Seed J Geo)as(c&z&msg&Visit&Name&_&End&_&Prefix&Snap).
destruct(YOn start sys(Yh guestFn_process_unchecked_system_transaction) (evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Sys)as(out&Out&Site).
pose proof(YhgZ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out Site U P Time Run Pair Cell c after msg Visit Name Here)as Keep.
destruct Geo as[_ _ Key Bound _ _ _].
destruct Seed as(_&_&Bt&Tk).
split.
- apply(YJE sys c after bs tab log buf Prefix).
intros x P0;pose proof(w2n_lt msg);apply Keep;destruct P0 as[A|[-> | -> ]];try rewrite Yq by lia;lia.
- intros t W;apply Snap;intros x A C;rewrite(W x A C);apply Keep;lia.
Qed.
End QcCs.
Module QcCt.
Import QaI Qac Q9n QH7 Qcb Qah Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qai QfF QaH Qab QN QT QJ QQ QG Qag Qa6 Qb8 QaB QSa QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhgc args sys log input ctxt s0 k b lower bo arr pl rows n bs cell be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->YbR b bo arr pl rows n bs cell ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->Yvc args b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YYp start b lower M(Yaa _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_&Loc).
rewrite BeB,Be in Name;injection Name as<-.
intros(vs&fn&ls&rt&_&_&Es)Root.
intros J.
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in J.
destruct location_keys_checked as(_&CJ&_).
rewrite(proj2(Yaf _ _ CJ _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "journal")YdE YpB=true)ToB))in J.
exact(proj1(proj2(proj2(proj2(proj2 Loc))))_ J).
Qed.
End QcCt.
Module QcCu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QcBU QcAI QcAJ Qc41 QcAH QT QU Q0d Qaca Q77 Qb3 Qan Qah QaE Qf8 QDV QQ Qba QeU Qac Qai Qig Q6W QacP QJ QaU Qab Qdw QY QaR QN QG QF0 Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yhgd input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai(band_owns base bs buf)key stop in YaV warmed bs tx msg fence first owns ->Yff warmed bs pl rows n bo arr tx log builder msg fence first ->Yet warmed bs tx key ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YgA warmed bs outer ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\YpH warmed post bs outer log buf.
Proof.
intros D start Sys Active At U P Time base owns G(Ix&Oh)Mode Order Floor K Al Gap Seed Low Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd8E input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl(or_introl O))D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop(band_owns base bs buf)Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry))as V.
assert(Te:lower<=clock ef).
{ pose proof(YaP _ _ _ _ V)as T;rewrite Call in T;cbn[snd]in T;lia. }
pose proof(YiX warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(Pre:band_state warmed bs tx msg fence first base outer log buf ex).
{ split;[apply Yzj;exact(YC8 ex bs tx msg fence first owns _(fun b n O=>or_introl O)G)|intros x _;reflexivity]. }
pose proof(YheW input ctxt s0 k sys ex ef val lower warmed base outer buf bs pl rows n bo arr tx log builder msg fence first key D Sys V U P Te Floor Low ltac:(lia)Seed ltac:(lia)EndBuf Pre(proj1 I)(proj1(proj2 I))(proj2(proj2 I))Order eq_refl(YC6 warmed ex bs tx key Mode eq_refl eq_refl eq_refl)Call)as Kept.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exact(proj2 Kept)]]]].
Qed.
End QcCu.
Module QcCv.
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
Import Qbf Qc41 QcAH QZ Qch QacX Q2D QacF QacZ Qaa Qap QQ QZJ Qac Qai Qig Qaf QacP QJ QbK Qdx Qdw Qdb QY QN QG Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import asm.
Import panLang.
Local Opaque Yi guestAst.
Lemma Yhge {F}(s:state 64 F)bs tx msg fence first owns outer log buf a:YaV s bs tx msg fence first owns ->YgA s bs outer ->w2n(YE bs)<=w2n buf ->w2n buf<=w2n tx ->YhcY bs outer log buf a ->forall hp,Yn s hp ->w2n a+8<=w2n hp/\forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w.
Proof.
intros(h&os&fs&ws&H&_&_&B&T&Fm&M&Top&_) (_&_&Bt&Tk)L U W hp P.
unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof(w2n_lt h).
assert(Fit:w2n a+8<=w2n tx)by(destruct W as[C|[-> | -> ]];try rewrite Yq by lia;lia).
split;[lia|intros off I Eq;apply(f_equal w2n)in Eq].
assert(off<=168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yq in Eq by lia;lia.
Qed.
Theorem Yhgf {F}(en s t:state 64 F)child bs tx msg fence first owns outer log buf:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en YpI s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YpI,s)=(None,t) ->YgA s bs outer ->w2n(YE bs)<=w2n buf ->w2n buf<=w2n tx ->YpH s t bs outer log buf.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
intros Seed Low High a W.
destruct(Yhge s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit&Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
Theorem Yhgg {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv outer log buf:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en Ygq s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YgA s bs outer ->w2n(YE bs)<=w2n buf ->w2n buf<=w2n tx ->YpH s t bs outer log buf.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
intros Seed Low High a W.
destruct(Yhge s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit&Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yez Ygq s(YnW a(memory s a))Ygq).
{ refine(YAr _ _ _(YyH a(memory s a))Y5b _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure u z o(YN _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QcCv.
Module QcCw.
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
Import QaB Qc41 Qbm QZ QT QU Q0d Qaa QaL QQ Qab Qdw Qbj Qs2 Qb8x Qbh QaR QN Qau Qat QaT Qc9 Qjf QbE Q3n.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Lemma Yhgh {F}(s t:state 64 F)bs tx msg fence first addr key value ret tab owns:mapped s ->Y7 s bs tx msg fence first owns ->Yl s msg 152=Word addr ->Ya s(strlit "t")addr ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YgA s bs tab ->Yl t tab 56=Yl s tab 56.
Proof.
intros M(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot ArgD Key Val Run(Outer&_&Bt&Tk).
destruct(Ybv s msg _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&r&post&WarmEq& ((_&Dptr) &_)).
change(Yl s msg 152=Word(Yo r))in Dptr;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Ylk s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix&tail&Pre&Last&Eold).
destruct(Ybv s bs block_rows prefix(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq0& ((_&Qs) &_)).
change(Yl s bs 32=Word(Yo q))in Qs.
assert(Addr:Yo q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yo r<>Yo q)by(intro Bad;exact(Yf16(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
assert(Seg:YV q tab 88)by(left;auto).
destruct(YcE s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low&Size&End).
exact(Keep tab 88(tab+n2w 56)%w Low Size End(proj1(YfV _ _)Peer tab 88 Seg)ltac:(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia)).
Qed.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Theorem Yhgi {F}(s t:state 64 F)child tab key bs tx msg fence first owns outer:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->YgA s bs outer ->Yl t outer 56=Yl s outer 56.
Proof.
intros M K Ev(D&Slot)MsgSlot G Run Seed.
destruct(Ydh s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaG warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yj z=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Yhb 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(YOk:=st)in*end.
change(Yl(Yj t)outer 56=Yl s outer 56);rewrite Outer,EndFrame,Inner.
exact(Yhgh YOk fin bs tx msg fence first tab key(n2w 1)rv outer owns M(Yzj YOk _ _ _ _ _ _ G)MsgSlot eq_refl eq_refl eq_refl SetCall Seed).
Qed.
End QcCw.
Module QcCx.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD QcH QcAK QcCw Qc41 QcAH QZ QT QU Q0d Qakc QyU QacG Qaka Qaa Qap Qf8 QaL QDV QyM QQ QDS QeU Qac Qaix QacQ QaZ Q6W QJ Qab QhN Qdw Qbj QaJ QN Qau QF0 Qaz Qae Qacv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Lemma guard_word {F}(s:state 64 F)bs outer log buf child:YgA s bs outer ->w2n(YE bs)+64<=w2n log ->w2n buf<=scratchStart ->w2n log<=w2n buf ->YH child ->forall x,YhcY bs outer log buf x ->x<>(child+n2w 64)%w/\x<>(child+n2w 184)%w.
Proof.
intros(_&_&Bt&Tk)L B Lb(Lo&Hi&_)x W.
change scratchEnd with 2965299200 in Hi.
assert(Fit:w2n x+8<=scratchStart).
{ destruct W as[C|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt buf);lia);lia. }
split;intros E;rewrite E,Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yhgj {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns -> (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->Yff copied bs pl rows n bo arr tx log builder msg fence first ->Yet copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->YgA copied bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=scratchStart ->owns(YE bs)(Yds(YE bs)(YCW buf)) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\(Yff warmed bs pl rows n bo arr tx log builder msg fence first/\Yet warmed bs tx key) /\YaV warmed bs tx msg fence first owns/\YpH copied warmed bs outer log buf.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Seed Gap B Lb Bh Band Run;pose proof(reached_root YlD copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(YC6 copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YFM,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YJ2 copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya5 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd7M mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact(Yddz mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].
intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X&Y).
destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid x X Y),Mem.
- destruct(Ya5 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd7M mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8W paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(Yddz mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip&Mp).
exact(Yde2 paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Ip Mp(YcyG warmed bs pl rows n bo arr tx log builder msg fence first(YC8 warmed bs tx msg fence first owns _ Cover Gw))Warm). }
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
assert(Bp:YpH copied paid bs outer log buf).
{ intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X&Y).
destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Paid x X Y),Mem. }
apply(YJE copied paid warmed bs outer log buf Bp).
pose proof(Yhgi paid warmed child tab key bs tx msg fence first owns outer(YI _ _ _ _ Fee Mm)Kp Ep Sp Vp Gp Warm(YyX _ _ _ _ _ _ Seed Bp))as Peer.
intros x[W|[-> | -> ]].
+apply Keep;left;exists(YE bs),(Yds(YE bs)(YCW buf)).
split;[exact Band|unfold YD,Yds;pose proof(Yhca buf B);lia].
+apply Keep;left;exists bs,80;split;[exact Bs|].
destruct Seed as(_&_&Bt&Tk);unfold YD;rewrite Yq by(pose proof(w2n_lt buf);lia);lia.
+exact Peer.
Qed.
End QcCx.
Module QcCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QcAK QcCu QcCv QcCx QcAI Qc41 QcAH QZ QT Qch QakZ Qm6 Qaca QacX Q2D Qaw Qb3 QacU QacZ Qan Qap Qbk Qah QaE QaL QQ Qba QeU Qac Qai Qbr Ql4 Qig Q6W QJ QaU Qab Qdw QMR QY QN QG Qaz Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yhgk input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->Yl en child 112=Word msg ->YdH gate child msg ->YH child ->let base:=YS bs pl rows n bo arr tx log builder fence first in let band:=band_owns base bs buf in YaV gate bs tx msg fence first band ->Yff gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgA gate bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(Yf1,gate)=(YdZ false rv,ended) ->YaV ended bs tx msg fence first band/\YpH gate ended bs outer log buf.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Handle Fr base band G Ig Order Floor Seed Low Big Bound High Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:band fence(w2n first-w2n fence))by(left;right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first band ->YpH gate u bs outer log buf ->YaV ended bs tx msg fence first band/\YpH gate ended bs outer log buf).
{ intros u V E Gu Bu;split.
- exact(Yd7d start en u ended lower child bs tx msg fence first band rv Ms(Yaa _ _ _ D)U P Root Ev0 Cells Fr Link V Reg Gu E Tm).
- apply(YJE gate u ended bs outer log buf Bu).
exact(Yhgg start en u ended lower child bs tx msg fence first band rv outer log buf Ms(Yaa _ _ _ D)U P Root Ev0 Cells Fr Link V Reg Gu E Tm(YyX _ _ _ _ _ _ Seed Bu)ltac:(lia)High). }
destruct(YJM gate ended false rv bs tx msg fence first band M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(_&Next&End);exact(Finish gate(reached_trans _ _ _ _ _ _ Guard Next)End G(fun _ _=>eq_refl)). }
pose proof(path_mapped _ _ _ _ M At)as Mc.
set(owns:=Yai band key stop).
assert(Cover:forall b n,base b n ->owns b n)by(intros;left;now left).
destruct(Yddy gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig(YC8 copied bs tx msg fence first owns base Cover Gc)Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbk.reached_byte_order _ _ _ _ At))as(Ic&Mode).
pose proof Obs as(Ptr&_&Keep).
assert(Bc:YpH gate copied bs outer log buf).
{ intros x W;apply Keep;left;exact(proj1(Yhge gate bs tx msg fence first band outer log buf x G Seed ltac:(lia)High W key Ptr)). }
pose proof(YyX _ _ _ _ _ _ Seed Bc)as Sc.
destruct(YNJ gate copied child bs tx msg fence first band key stop Fr G Handle Obs)as(tab&Ec&Slot&Msg).
assert(Sl:Yan copied child 168 tab)by(split;[apply(Ycr copied child 168 Mc Fr);[lia|reflexivity]|exact Slot]).
pose proof G as(h&_&_&_&H&_&Hi&_&T&Fm&Fst&Top&_).
change(w2n Yy)with scratchStart in Hi.
destruct(Yhgj copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf Mc Fr Key Ec Sl Msg Gc Cover Ic Mode ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop band Al Gap)Sc Low Big ltac:(lia)ltac:(lia)ltac:(left;right;auto)Tail)as(warmed&fin&W&End&Back&Kw& (Iw&Mw) &Gw&Bw).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(Yhgd input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Iw Mw Order Floor Kw Al Gap(YyX _ _ _ _ _ _ Sc Bw)Low Bound High End)as(post&z&Stores&Done&Eq&Gz&Bp).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
pose proof(YyX _ _ _ _ _ _(YyX _ _ _ _ _ _ Sc Bw)Bp)as Sp.
pose proof(Yd7a en post z child bs tx msg fence first owns Me Ev0 Cells Fr Link Pub(or_introl Reg)Gz Done)as Gend.
pose proof(Yhgf en post z child bs tx msg fence first owns outer log buf Me Ev0 Cells Fr Link Pub(or_introl Reg)Gz Done Sp ltac:(lia)High)as Bz.
destruct Same as(Next&EndArm).
assert(Fz:Yj end_arm=Yj z)by(now rewrite Exit,Back,Eq).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ Guard Next)EndArm).
- change(YaV(Yj end_arm)bs tx msg fence first band);rewrite Fz.
exact(YC8 z bs tx msg fence first owns band(fun b l O=>or_introl O)Gend).
- change(YpH gate(Yj end_arm)bs outer log buf);rewrite Fz.
exact(YJE _ _ _ _ _ _ _ Bc(YJE _ _ _ _ _ _ _ Bw(YJE _ _ _ _ _ _ _ Bp Bz))).
Qed.
End QcCy.
Module QcCz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbXH Qb8 QT Qul Qba Qai Qaf QboR QJ Qec Qab Qdw QfF QY QN QG Qaz QYM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yhgl input ctxt s0 k b sys fin lower rv after bs0 tx0 msg0 fence0 first0 owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys YaA after ->YaV after bs0 tx0 msg0 fence0 first0 owns ->Yaj bs0 tx0/\Ygz after tx0(YE bs0) /\Yb0 after bs0 tx0.
Proof.
intros D start At Entry Frame U P Ord SysRun After G0.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(YgMn input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
destruct(Rows fin rv SysRun Ord)as(en&last&child&m&te&before&returned&out&tx&log&builder&operand&InitialGas&Credit&Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first&G&Ix&hp&other&Hp&Linked&Links& (a&z&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YQe;[exact C|eapply reached_trans;[exact Site|apply YrU]|eapply reached_trans;[exact After|apply YrU]]).
subst en.
destruct Block as(_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct G0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
destruct Ix as((_&Cache&Idx) &_);exact(conj Order(conj Cache Idx)).
Qed.
End QcCz.
Module QcD0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb9 QDF Qas QZ QT QU Qgi Qaw Qb3 QKL Qaa Qah QQ QcZ Qof Qac Qai Qb5X Qbr5 QbX Qaf QboR QJ QaU QLa Qqs Qfv QfF QY QN QG QBu Qby QYM Qb5J Qbr0 Qbr2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Import Qt5 Qgk Qm6 QazA QaB QZm Qc4 Qc6Q QdB Qwm Qau.
Theorem Yhgm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->forall actual,reached body sys YaA actual ->exists frame msg te tx log buf fence first floor,Ya actual(strlit "msg")msg/\opened_child_layout actual frame/\Yl actual frame 112=panSem.Word msg/\ YhR actual msg te/\YdH actual frame msg/\YgJ actual msg bs/\ Ydg actual bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yb7 actual tx/\system_builder_geometry sys bs tx arr buf floor/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh4I input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros actual Here.
assert(Cs:code sys=Yi)by exact(YN _ _(proj1 M)_ _ At).
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh4K wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(Yest call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh4O input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence) (Yai owns packet top)address D Un Pn(fun b len Own=>or_introl Own) (reached_trans _ _ _ _ _ _ At Psite)Name Empty Reservation Recipients Pc Preserved Body BodyTime)as(after&tailfin&_&TailAt&_&_&_&_&NameA&Layout&_&LinkOpened&EnvOpened&HandleOpened&RecipientOpened&_&Owned&_&_&_&Below).
assert(actual=after)by(eapply YQe;[exact Cs|eapply reached_trans;[exact Here|apply YrU]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(YrU after)))]).
subst actual.
exists frame,msg,te,tx,log,buf,fence,first,floor.
split;[exact NameA|split;[exact Layout|split;[exact LinkOpened|split;[exact EnvOpened|split;[exact HandleOpened|split;[exact RecipientOpened|]]]]]].
pose proof Owned as(hp&os&fs&ws&HOpened&AlOpened&Max&BT&TF&FM&MF&FH&B0Opened&Ts&_).
split.
- destruct Owned as(hO&oO&fO&wO&Hs&AOpened&Cap&Sh&Tx&Fm&Mf&Fh&Bs0&Ts0Opened&Bl&Tr&Wa& (Each&Aside) &ND&Bounds).
exists hO,oO,fO,wO;split;[exact Hs|split;[exact AOpened|split;[exact Cap|split;[exact Sh|split;[exact Tx|split;[exact Fm|split;[exact Mf|split;[exact Fh|split;[exact Bs0|split;[exact Ts0Opened|split;[exact Bl|split;[exact Tr|split;[exact Wa|]]]]]]]]]]]]].
split;[split;[|exact Aside]|split;[exact ND|intros;apply Bounds;now left]].
intros qO IO;destruct(Each qO IO)as(Rdy&Apart);split;[assumption|].
intros bO lenO dO n0 OOpened Seg;exact(Apart bO lenO dO n0(or_introl OOpened)Seg).
- split;[|exact(conj Builder JournalName)].
rewrite YHw in Run,At.
destruct(YaG Qc4.fresh_tx_call YeWh sys fin rv eq_refl Run)as(mO&FreshO&_).
assert(VisitOpened:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(YeWg start sys mO M Base VisitOpened FreshO)as(tx0&Ts0Opened&FieldsO).
destruct ts_checks as(_&_&_&_&_&_&Mt&Mb&_).
rewrite(proj2(YhVk sys mO after YaA Cs FreshO(reached_trans _ _ _ _ _ _ Psite TailAt)(or_intror(conj Mt Mb)))),Ts0Opened in Ts;injection Ts as<-.
apply(Yic mO after tx0 FieldsO);intros spec IO;pose proof(YDh spec IO).
unfold Yl;pose proof(w2n_lt hp);rewrite Below by(rewrite Yq by lia;lia).
rewrite(table_older_words _ _ _ _ Prefix)by(rewrite Yq by lia;lia).
apply(TxW mO FreshO);left;unfold YD;rewrite Yq by lia;lia.
Qed.
End QcD0.
Module QcD1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QDF QZ Qch Qm6 QyW Qaa Qap QpM QUd QaL QQ QaH QDS Qdg Qgk QBU Qof Qac Qai Qay Qbr Ql4 Qig QboR QJ Qab Qdw QfF QY QN Qln QG Qao Qae Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Lemma Yhgn {F}(start s post:state 64 F)lower child msg te bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YaA s ->lower<=clock post ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->YaV s bs tx msg fence first owns ->evaluate(preparation,s)=(None,post) ->memory post=memory s \/exists dispatch ended val,reached YaA s YaN dispatch/\ evaluate(YaN,dispatch)=(YdZ false val,ended) /\ memory dispatch=memory s/\globals dispatch=globals s/\memory post=memory ended/\ Yer child/\YH child/\Yan dispatch child 112 msg/\ YdH dispatch child msg/\YgJ dispatch msg bs/\ YaV dispatch bs tx msg fence first owns/\YgY dispatch(child+n2w 168)%w.
Proof.
intros M0 Base U P Here Time Layout Link(Size&Gap&Env&Zero)Inputs Handle Warm Run.
pose proof Layout as(Rec&Ev&_).
pose proof(path_mapped _ _ _ _ M0 Here)as M.
destruct(Yaz YA preparation s)as(work&W).
destruct(YDx s post work(proj1 M)Run W)as[(Data&_)|(depth&finish&rv&j&_&Eq&PrepRun&_&Data&_&_&Visit)].
{ left;exact(f_equal fst Data). }
right;pose proof(YrU s)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
destruct(YSN false depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbH _ _ _ _ Depth)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ Depth)as Byte.
assert(WarmE:YaV dispatch bs tx msg fence first owns).
{ change(YaV(Yj dispatch)bs tx msg fence first owns);rewrite Frame.
change(YaV depth bs tx msg fence first owns).
apply(YJ2 s depth bs tx msg fence first owns hp hp Warm Ptr Top Align(conj(N.le_refl _)Hi));[now rewrite Globals|now rewrite Globals|exact Domain|exact Byte|intros;now rewrite Mem]. }
assert(Ready:YgJ dispatch msg bs).
{ change(YgJ(Yj dispatch)msg bs);rewrite Frame;change(YgJ depth msg bs).
unfold YgJ,Yl in*;now rewrite Mem. }
assert(WarmHandle:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg).
unfold YdH,Yl in*;now rewrite Globals,Mem. }
assert(DepthSlots:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
exists dispatch,ended,val;split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[change(memory(Yj dispatch)=memory s);now rewrite Frame|].
split;[change(globals(Yj dispatch)=globals s);now rewrite Frame|].
split;[rewrite(f_equal fst Data:memory post=memory finish);change(memory(Yj finish)=memory ended);now rewrite End|].
split;[exact DepthSlots|split;[exact Rec|]].
split.
{ change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom L). }
split;[exact WarmHandle|split;[exact Ready|split;[exact WarmE|]]].
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
apply(YvO start s depth dispatch lower child _ M0 Base U P(reached_trans _ _ _ _ _ _ Here Prep)ltac:(lia)Layout Visit Eq At).
destruct(Yuu child Rec)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcD1.
Module QcD2.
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
Import QaD QcH QcBU QcAI QcAJ Qc41 QcAH QDF QZ QT Qag Qch Qm6 QU Q2i Q77 QoG QFM Qcu Q7f Qan Qaa Qap Qah Qajt QaE Qf8 QaL QyM QQ Qba QeU Qac Qai Ql4 Qig Qaf QJ QaU Qab Qaj Qbv Qdw QMR QY QaR QN Qau Qln QG Qaz Qq9 QOm QbE.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem Yhgo input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Yff en bs pl rows n bo arr tx log builder msg fence first ->YaV en bs tx msg fence first(band_owns(YS bs pl rows n bo arr tx log builder fence first)bs buf) ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgA en bs outer ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YaN,en)=(YdZ false rv,ended) ->exists gate z,reached YaN en Yf1 gate/\evaluate(Yf1,gate)=(YdZ false rv,z) /\ Yj ended=Yj z/\ YaV gate bs tx msg fence first(band_owns(YS bs pl rows n bo arr tx log builder fence first)bs buf) /\ Yff gate bs pl rows n bo arr tx log builder msg fence first/\YdH gate child msg/\ YpH en gate bs outer log buf.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Handles G Order Floor Ord Seed Gap Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=band_owns base bs buf).
assert(Gx:YaV ex bs tx msg fence first owns)by(change(YaV(Yj ex)bs tx msg fence first owns);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros cell Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)ltac:(intros x H;destruct(Q x H)as(d&l&O&C);exists d,l;exact(conj(or_introl O)C))Call)as(Ge&Word).
assert(Fex:Yj ex=Yj en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles(f_equal(@Yx _)Fex)(f_equal(@memaddrs _ _)Fex)(f_equal(@be _ _)Fex))as(Ix&Ox).
pose proof(YdcF input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Time Floor Ix Order Arg(Yddw ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->load_table(memory ef)msg j=load_table(memory ex)msg j).
{ intros j Off;unfold load_table;rewrite Word;[reflexivity|left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Ox. }
assert(Te:lower<=clock ef).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry AtEx))as T;rewrite Call in T;cbn[snd]in T;lia. }
assert(Pre:band_state en bs tx msg fence first base outer log buf ex).
{ split;[apply Yzj;exact Gx|intros x _;exact(f_equal(fun f=>memory f x)Fex)]. }
pose proof(YheW input ctxt s0 k sys ex ef val lower en base outer buf bs pl rows n bo arr tx log builder msg fence first ptr D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Te Floor Gap ltac:(lia)Seed ltac:(lia)EndBuf Pre(proj1 Ix)(proj1(proj2 Ix))(proj2(proj2 Ix))Order Arg(Yddw ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Kept.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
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
assert(Eg:Yj gate=Yj ef)by(now rewrite Gp,FramePost).
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit,Z|]]].
split;[change(YaV(Yj gate)bs tx msg fence first owns);rewrite Eg;exact Ge|].
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first(conj Iy Oy)(f_equal(@Yx _)Eg)(f_equal(@memaddrs _ _)Eg)(f_equal(@be _ _)Eg))|].
split;[exact Handle|exact(proj2(band_state_frame en ef gate bs tx msg fence first base outer log buf Eg Kept))].
Qed.
End QcD2.
Module QcD3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QcAK QcCy QcCa QcCz QcD0 QcAI QcD1 QcD2 QcCo Qc41 QcAH Qb8 Qas Q4Z QT QU Qaw Qan Qah Qajt QaE QUd Qul QQ QaH QnJ QeU Qai Qb5X Q6W QJ Qec Qab QfF QY QaJ QaR QN QG Qaz Qt5 Qbb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yhgp input ctxt s0 k b sys fin lower bs pl rows n bo arr cell rv after msg tx0 log buf floor0 tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->Ya after(strlit "msg")msg ->YbF after msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx0 arr buf floor0 ->w2n YG<=w2n bs ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n buf ->YgA after bs tab ->YhgW after bs buf ->forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->YpH after post bs tab log buf/\YhgD post bs buf.
Proof.
intros D start Beacon Entry Frame U P Cut Run S Cell Here Name Warm J Geo Sponge Low Gap Bound Seed Snap post Eval Time.
pose proof(reached_trans _ _ _ _ _ _ Beacon Entry)as Sys.
destruct(YOn start sys body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Sys)as(out&Out&Site).
destruct(Yhgm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S Cell after Here)as(child&m&te&tx&j&buf1&fence&first&floor&Nm&Layout&Link&Empty&Handle&Input&G&Fields&Geo1&J1).
unfold Ya in Name,Nm;rewrite Name in Nm;injection Nm as<-.
rewrite J in J1;injection J1 as<-.
pose proof(system_builder_key _ _ _ _ _ _ Geo1)as K1;rewrite(system_builder_key _ _ _ _ _ _ Geo)in K1;injection K1 as<-.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo1)as Bt.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo1)as Ab.
destruct(Yhgl input ctxt s0 k b sys fin lower rv after bs tx msg fence first _ D Beacon Entry Frame U P Cut Run Here G)as(Order&Cache&Idx).
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(Yhcd after bs tx msg fence first base buf G(conj Warm Fields)ltac:(pose proof(proj1 Order);lia)ltac:(lia)ltac:(lia) (proj2(Snap after(fun _ _ _=>eq_refl))))as Plus.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args bd ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args bd ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yhgn start after post lower child msg te bs tx fence first _ M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Sys Here)Time Layout Link Empty Input Handle Plus Eval)as[Skip|(en&ended&val&V&Call&Mem&Gl&Exit&Cells&Fr&Slot&Wh&Inputs&Ge&Ord)].
{ split;[intros x _;now rewrite Skip|].
intros t Keep;apply(YhgE after bs tx msg fence first base buf(Yzj after _ _ _ _ _ _ Plus)t);intros x H;now rewrite(Keep x H),Skip. }
pose proof(YbH _ _ _ _ V)as Dom;pose proof(QUd.reached_byte_order _ _ _ _ V)as Byte.
assert(Ix:Yff en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ split.
- split;[apply YcyG;exact(YC8 en bs tx msg fence first(band_owns base bs buf)base(fun b n O=>or_introl O)Ge)|].
exact(conj(Yx2 after en _ _ Cache Gl Dom Byte Mem)(YEI after en _ _ Idx Gl Dom Byte Mem)).
- destruct G as(h&os&fs&ws&_&_&_&B&T&Fm&_).
destruct Warm as(W1&W2);unfold ordered_message_handles;rewrite Mem;split;lia. }
pose proof(reached_trans _ _ _ _ _ _ Here V)as Visit.
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
assert(Be:YpH after en bs tab log buf)by(intros x _;now rewrite Mem).
destruct(Yhgo input ctxt s0 k sys en ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf D Sys Visit U P T Cells Fr Slot Wh Inputs Ix Ge Order Sponge Ord(YyX _ _ _ _ _ _ Seed Be)Gap Bound ltac:(lia)Call)as(gate&z&At&R&Back&Gg&Ig&Hg&Bg).
pose proof(YJE _ _ _ _ _ _ _ Be Bg)as Before.
pose proof Wh as(_&Ev&_).
destruct(Yhgk input ctxt s0 k sys en gate z val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf D Sys Visit At U P T Ev Cells(proj2 Slot)Hg Fr Gg Ig Order Sponge(YyX _ _ _ _ _ _ Seed Before)Gap ltac:(lia)Bound ltac:(lia)R)as(Gz&Bz).
assert(End:memory post=memory z)by(rewrite Exit;exact(f_equal(@memory _ _)Back)).
split.
- intros x W;rewrite End,(Bz x W);exact(Before x W).
- intros t Keep;apply(YhgE z bs tx msg fence first base buf(Yzj z _ _ _ _ _ _ Gz)t);intros x H;now rewrite(Keep x H),End.
Qed.
End QcD3.
Module QcD4.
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
Import QcD Qno QA1 QbRJ Qb9G Qup QbqG Qas QZ Qag Qlx Qa3 Qgo Qcj QaE QoL Qbp QaP QQ QaH Qac Qab Qm2 QN Qat Qae QcU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yay last ws item ->Yau(YV row)item.
Section Exit.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem Yhgq endrun tailfin ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->Yj tailfin=Yj endrun ->lower<=clock endrun ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->G x/\Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->YcB tailfin bs.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready.
destruct(Yh3K head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&J).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YzM;[exact Frame|exact Live]. }
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After Low Addr Epi)as(_&_&Replay&_).
pose proof(YRL(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ J)as Rx.
destruct(proj1(Replay(Yf1z(dec_clock x)mid bs tx msg Frame Rx)))as(_& (_&hp&item&P& (D&Cell) &R&W) &_).
pose proof(YI _ _ _ _ Epi M)as Me.
apply(Yov fin tailfin bs(eq_trans Exit End)).
pose proof(YO6 ep fin Root)as Mem.
destruct(evaluate_invariants _ _ _ _ Root)as(Dom&_&Byte&_).
exists hp,item;split.
- unfold Yn.
assert(Key:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yao(strlit "heap_ptr")(fun _=>false)_(YoO,ep)(proj1 Me)_ _ _ Root).
- apply forallb_forall;intros row _;reflexivity.
- reflexivity. }
rewrite Key;exact P.
- split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|exact(conj(Yh6 ep fin hp item Mem Dom Byte R)W)].
Qed.
End Exit.
End QcD4.
Module QcD5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qbm Qas QZ Qb3 Qaa Qgo QMz QcF QaR Qau QaT Qae QbE Qfu.
Open Scope N_scope.
Import list.
Import extra.
Lemma Yhgr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop:word 64):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y7 s bs tx msg fence first owns ->88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YcB s bs ->YcB t bs.
Proof.
intros owns(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&Tx&Warm&Group&_)L B Packet End D Byte Keep Keys(h&item&P0& (Domain&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Yba s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaL record_offset]in Q;congruence. }
subst item.
exists hp,q;split;[unfold Yn;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact H|split].
- split;[now rewrite D|].
unfold Yl;rewrite Keep;[exact Cell|].
intros i Hi Eq;apply(f_equal(@w2n 64))in Eq;pose proof(w2n_lt stop).
rewrite !Yq in Eq by lia;lia.
- split;[|exact W].
apply(Yfc s t hp q R D Byte).
intros b len x Seg C;apply Keep;intros i Hi Eq;subst x.
pose proof(Apart packet(w2n stop-w2n packet)b len(or_intror(conj eq_refl eq_refl))Seg)as Gap.
unfold YD in C;unfold YU in Gap.
rewrite Yq in C by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QcD5.
Module QcD6.
Import QnM QbYP Q1X Qb8r Qb8q Qb8p Qan Qbo6 Qaxc QbnA QbnB QboS QbqN QbqA Qbr9 QbrA Qbq7 Qaa QNk Qo3 Qayc Qc2y Qbc7 QaI QzF QbYO QfY Qbs9 QmW QbSs QoL QbRJ QaP Qiq Qc2z Q8h QeJ QbSr QbSq QbSp QbSo QcE QbRK QbSm QbSi QbSl QbSk Qb7 Qb6B QbSK QmB Qa3 QbSH Qc30 Qb8k QEj Qag Qb5 Q4Z Qc3z Qc3y Q1J Qc41 QJc Qc43 Qb5X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb3 Qas Qai QbU QfF QaH QU Qab QN QT QJ QG Qt5 QbXY Qc48 Qc49 Qbz9 QbzF Qc4A Qc4B Qc4C Qc4F.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaH.
Import Qc30 QzU FrameIterationWork QaF Qlx Qb63.
Import QN Qb5X QfF Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QT QJ.
Open Scope N_scope.
Import QaD Qas Qb3 QU QbU QeN QJ.
Import alignment.
Import Qai.
Import panLang.
Import Qae.
  Import Qt5 Qai.
Import list.
Import pan_commonProps.
Import Qae QaD QU QT QJ Qas.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import Qb3 QaD QG QeN Qas.
Import QuJ QzU Qlx QKn QbU Qt5.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6Y.
  Import Qc43 Qaf QSa Qd5 Qcb Qan QQ QG QY Qab Qac Qah Qb4 QoP Qaw Qbr9 QbrA QaT Qaa Qc6b Qb8Y QbSF Qc30.
  Import QbU7 QeD BBCopy Qc6c Qf3 Qyp QbW7 Qc6d QbW0 Qb56 QtD Qb5.
Import Qc6e QbTL Qc6l Qyo QfY QU.
Import Qbby QZl Qc6q Qc6u QE5 QbWs QA1 Qiq Qup Qe5 QbWy Qbij Qbik Qbil Qbin Qbiq Qbir Qbis Qc7C QbcD Qc7D QbWz QbmQ Qc7E QbmR Qc7I Qc87 Qc88 Qc89 QbWv QbgI QbWx QbWw QbzG QH8 Qc8A QbmT Qba QfK Qc8D QbvG Qbw7 Qc8O QbvH QbvS Qc8R QbvF Qov QbnE QbU8.
Definition dispatch_snapshot(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo(a:state 64 HostMemory.HostMemory):Prop:=Yfn bs tx msg fence first a/\ Yge a bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals a)YeE=Some(ValWord kb) /\ storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb.
Import Qc8T QbqD Qbru Qc8W Qc8c QbyM Qc8d Qbzg QbzU Qbza Qc8Q Qc8e QbsJ QbsX QbsY Qbt4 Qbt5 QbvE.
Lemma after_storage_cases n:List.In n YhWH ->~(160<=n<=164) ->n<>71 ->n<>84 ->n<>85 ->n<>255 ->~(n=244 \/n=250) ->~(n=241 \/n=242) ->(n=240 \/n=245).
Proof.
intros I No NS NL NW ND NQ NP;unfold YhWH in I;cbn[List.In]in*.
repeat destruct I as[<-|I];try contradiction;first[tauto|lia].
Qed.
Import QbvF Qbvo Qc8f Qbvn Qbvm Qc97 Qbw8 Qc6r Qbph Q3C QcA6 QcAG Qc99 QbqM Qlx Qio QcAf QcAl QcAv QcB6 QcBL QcBW QcBf QcC3 QcC7 QcCF QcCK QcCV QcCW QcCX QcAZ QcAS Qb7 QcAR QcCY QcAI QcCb Qb1c QcCs Qaz QcAH QcAK QaE Qc6p QcD3 QcA5 QcD4 QcD5 Qgo QcA3.
Definition beacon_mark_cache(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached sys_body sys Yec before/\ Ya before(strlit "out")packet/\evaluate(YaY,before)=(None,mark) /\ mark_cache_ready start sys mark bs arr packet.
Theorem Yhgs input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yf0S sys lower pl bo/\ (forall h z r,reached sys_body sys driver h ->evaluate(driver,h)=(Some(panSem.Return r),z) ->forall a,Yf0k h bs pl bo a ->memory z a=memory h a) /\ (beacon_mark_cache start sys bs arr/\YNZ sys fin rv bs pl rows n bo arr cell/\YcB fin bs/\ exists before mark,reached sys_body sys Yec before/\ evaluate(YaY,before)=(None,mark) /\ (forall a,scan_words start pl bo a ->memory mark a=memory before a)) /\ (YNk start sys lower(bo+n2w 24)%w/\YNk start sys lower(bo+n2w 32)%w) /\YNk start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(YhcL input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv D Beacon Local Entry Root U P Time Run Prior Sp Cell)as(after&tailfin&child&msg&before&mark&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&Msg&Warm&Journal&At&Child&Tail&Name&Inc&Mark&End&Clock&Target&Geo&Fit&Len&Cases).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhSN input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&EntryFrame&Pair).
destruct(Y9u input ctxt s0 k sys lower beacon sys bs pl rows n bo arr cell D Root Cut U P Beacon EntryFrame(YetH sys bo arr pl rows n bs cell Pair))as(Low&Initial&_).
destruct(YhSH sys bs arr Low Initial)as(Rows&tab&Empty).
destruct(Yhgb after input ctxt s0 k beacon sys fin lower bs bo arr pl rows n cell tx log buf tab floor rv D Beacon Entry Root U P Time Run Pair Initial Empty Journal Geo Cell At)as(InitBand&BandSnap).
destruct Cases as(launch&launched&head&endrun&ret&Visit&Call&Quiet&Active&Group&Head&Drive&E&Seed&HeadGroup&Joint& (Placed&BufHead&Place& (Aligned&RootFields) &SlotHead) &Orders&Marks&TimeH&Packets&Restore&Build).
pose proof(YhQ6 input ctxt s0 k beacon sys fin rv lower bs tx msg fence first _ head D Beacon First EntryFrame U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) (proj1 Joint)BufHead SlotHead)as ReadSeed.
assert(Mstart:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Mstart Root)as Msys.
pose proof(path_mapped _ _ _ _ Msys At)as Ma.
pose proof(path_mapped _ _ _ _ Ma Visit)as Ml.
pose proof(path_mapped _ _ _ _ Ml Head)as Mh.
pose proof(Yg9v head lower bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed)as SeededReads.
pose proof(YgBj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head lower D(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))))as ToSteps.
pose(ReadHead:=fun residual=>SeededReads(ToSteps residual)).
assert(Fences:w2n pl+64<=w2n fence/\w2n bo+72<=w2n fence).
{ pose proof Prior as((_&_&PL&_) & (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TX&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
destruct(YOn start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
assert(B80:w2n bs+80<=w2n log)by exact(YhQ8 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LogLow:88<=w2n log)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose(Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)).
pose(Live:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Seen.
pose proof(YetH _ _ _ _ _ _ _ _ Pair)as((SysBs&_) &_).
pose proof(YgAy input ctxt s0 k sys lower bs log D Root Cut U P SysBs Journal)as KeyGap.
assert(Sponge:w2n YG<=w2n bs)by lia.
pose proof(Yfzr input ctxt s0 k beacon sys fin lower rv head D Beacon Entry Root U P Time Run(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Meter.
assert(CutHead:lower<=clock head)by(pose proof(evaluate_clock _ _ _ _ Drive);lia).
pose proof(Yfzt input ctxt s0 k lower head bs tx msg fence first _ D U P Seen CutHead Meter Place(proj1 Joint)RootFields)as Base.
pose proof(Yfzs start head Meter BufHead(proj1(proj1 Base)))as SeedB.
assert(PathAt:forall cut,lower<=cut ->YgBZ start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->forall pre,Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut<=clock pre ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\Yb4 start pre).
{ intros cut Le WriterSteps.
assert(Uc:YC QG.entry_call start cut)by(intros p u f args q ls sh Full R0 Here E0 T A;exact(U p u f args q ls sh Full R0 Here E0 ltac:(lia)A)).
assert(Pc:YB QG.entry_call start cut)by(intros tag u sp fp R0 T;exact(P tag u sp fp R0 ltac:(lia))).
pose proof(YgBa input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen WriterSteps)as ShortSteps.
pose proof(YgBS input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen ShortSteps)as CopySteps.
pose proof(YgBO input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc Sponge B80 AfterLog Seen CopySteps)as OutSteps.
pose proof(YgBK input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen OutSteps)as MemSteps.
pose proof(YgBG input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen MemSteps)as Steps.
pose proof(YgB8 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog KeyGap Seen(fun a z j H On Run Next Cut Bh Bx W Rest=>proj1(Steps a z j H On Run Next Cut Bh Bx W Rest)))as Div.
pose proof(Yg9g input ctxt s0 k cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog head Seen Base Packets SeedB(fun a z j H On Run Next Cut Bh Bx W Short=>proj2(Steps a z j H On Run Next Cut Bh Bx W(Yg6J _ _ _ Short))Short) (YgB2 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen(YgB4 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen Div)) )as PrefixesAt.
exact PrefixesAt. }
pose proof(YgDX start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower PathAt(fun cut _ RR=>Yg9v head cut bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed(YgBj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head cut D Seen RR)))as CoupledAt.
pose proof(YgEb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Sponge Mstart(Qaw.Yaa guestAst _ s0 D)Seen U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time))as Memory.
pose proof(YhWG input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group)as CacheBase.
pose(Coupled:=fun Steps0=>CoupledAt(Memory(Yh6U start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps0))).
pose(Funded:=Yh6R start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
assert(FundedPast:Funded ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower/\Yrj head lower).
{ intro Steps.
destruct(Coupled(or_intror Steps))as(Pack&Reads).
assert(Past:YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
{ intros pre Prefix On High.
destruct(PathAt lower(N.le_refl _)Pack pre Prefix On ltac:(lia))as(Sep&Bank).
exact(conj Sep(conj Bank(Yg9w start pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(ReadHead Reads pre Prefix On ltac:(lia))Bank))). }
split;[exact Past|].
exact(Yh6T start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps lower(N.le_refl _)Past). }
pose(Snapshot:=dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
pose(LocalDispatch:=fun x y:state 64 HostMemory.HostMemory=>YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
assert(FullLocal:forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Funded ->LocalDispatch x y).
{ intros x y Hit RunD Steps.
destruct(FundedPast Steps)as(Past&Credit).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Yh3C start sys head x y endrun ret(proj1 Mstart)Root SelfPath Drive Hit RunD)as(z&Trace&On&Eq&ClockY).
pose proof(Yh3D head z lower ltac:(rewrite Drive;exact TimeH)Trace On)as Strict.
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)y(eq_sym Eq) (proj2(proj2(Past z Trace On Strict))))as JointY.
split;[|exact JointY].
destruct(YgHK start sys head x lower Mstart Root SelfPath Hit ltac:(rewrite Run;exact Time))as(pre&Prefix&OnPre&Before&FramePre).
exists lower,pre;exact(conj(N.le_refl _)(conj Prefix(conj OnPre(conj Before(conj FramePre(conj Past Credit)))))). }
assert(FullDispatch:(forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->LocalDispatch x y ->Snapshot x ->Inv y/\driver_orders bs pl bo msg tx head y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx LocalAt SnapshotAt.
destruct(classic((w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60)))as[Kind|NotSelf].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct Kind as[Code|Kind].
- rewrite Code in Fetch.
destruct(YhYd input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)Fetch RunD(conj Ix Ox)Lx(proj1 SnapshotAt))as(Post&Sy&Ly).
exact Post.
- destruct(YhWB input ctxt s0 k(w2n op)lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kind Fetch RunD(conj Ix Ox)Lx)as(Post&Sy&Ly).
exact Post. }
destruct(classic(w2n op=84))as[Code|NotStorage].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhSS input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=85))as[Code|NotWrite].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhST input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX Addr ltac:(lia)Len ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=255))as[Code|Not255].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(Yh5o cell dir floor packet stop input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LogsX LayoutX eq_refl PL LogEnd BA ltac:(lia)SP Nib(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=240 \/w2n op=245)))as[Code|NotCreateLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
refine(YhKU cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP PL ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)_).
pose proof(proj1 Ix)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yaj bs tx)by(split;[apply Yk3|];lia).
pose proof(reached_trans _ _ _ _ _ _ SelfPath Hit)as PathX.
refine(YhYo head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(YjX input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
refine(YhKM head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(YjX input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
exact(YhKF head cell dir floor packet stop input ctxt s0 k sys x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root PathX ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog LayoutX LogsX Sx eq_refl PL LogEnd BA ltac:(lia)Nib(YjX input ctxt s0 k sys _ head D Root SelfPath) (ex_intro _ _ SelfPath)InputFloor(proj1 Fences) (proj2 Fences)). }
destruct(classic((w2n op=241 \/w2n op=242)))as[Code|NotPaidLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(YhYg cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP eq_refl PL LogEnd BA ltac:(lia)Nib InputFloor(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=244 \/w2n op=250)))as[Code|NotQuietLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
pose proof(proj2 LocalAt)as JointY.
destruct JointY as(_& (evY&rY&aaY&akY&_&_&_&_&LY) &_).
destruct(proj1 LY)as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhYn cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))PL InputFloor ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)). }
destruct(classic(160<=w2n op<=164/\ YgDl x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)))as[(Range&LogReady)|NotLog].
{ pose proof(proj1 LocalAt)as AtHead.
destruct(YhVz start sys head x y lower(w2n op)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96)Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time)AtHead Range Fetch RunD AfterLog(proj1 Fences)(proj2 Fences)Ix Sx Ox Lx LogReady)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
{ unfold w2w in Fetch;rewrite Hash in Fetch.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YhVx start head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Mh Hit)PL B80 AfterLog LogEnd BA ltac:(lia)Mstart(reached_trans _ _ _ _ _ _ Seen Hit)Fetch RunD Ix Sx Ox Lx)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ destruct(classic((Ylf op \/w2n op=92) \/Ynd x(w2n op)))as[Kind|Rest].
2:{ assert(Case:YIE(w2n op))by exact(YgBh x op ltac:(tauto)NotHash ltac:(tauto)No).
exfalso.
pose proof(proj1 LocalAt)as AtHead.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
assert(NoMem:~Ynd x(w2n op))by(intro Rmem;exact(Rest(or_intror Rmem))).
assert(NoLog:~(160<=w2n op<=164)).
{ intro Range;apply NotLog;refine(conj Range _).
exact(YgLu x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1(proj1(proj2 SnapshotAt)))). }
apply NotCreateLaunch.
exact(after_storage_cases _(YhWI _(YgHM x _ Other(YgEY x _ NoMem Case)Safe) (fun Kind=>NotSelf(or_intror Kind)))NoLog(fun Self=>NotSelf(or_introl Self)) (fun LoadOp=>NotStorage LoadOp) (fun StoreOp=>NotWrite StoreOp) (fun SD=>Not255 SD) (fun Qop=>NotQuietLaunch Qop) (fun Pop=>NotPaidLaunch Pop)). }
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
destruct(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))as PathX.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
assert(Interval:Ycs y/\ (forall key,List.In key Yjt ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ FLOOKUP(globals y)(Yag true)=FLOOKUP(globals x)(Yag true) /\ (forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ forall top a,Yn x top ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yf0g head a)) ->w2n a+8<=w2n top ->YgKD bs log a ->memory y a=memory x a).
{ pose proof(proj1 Ix)as(top&_&_&_&Ptr&_&Max&_).
destruct Kind as[Ar|MemoryCode].
- destruct(YgKR input ctxt s0 k sys x y op bs pl tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Digits KeyFloor PL KeyGap(proj1 Ix)Sx)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(Gap&Frontier&Work)];[exact(Mem a L(N.le_trans _ _ _ Z Max)Safe)|].
destruct(proj1(Yf0i input ctxt s0 k sys driver head a D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))Work)as(Da&Ka).
destruct(YgKR input ctxt s0 k sys x y op bs a tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Da Ka ltac:(lia)KeyGap(proj1 Ix)Sx)as(_&_&_&_&MemA).
exact(MemA a(N.le_refl _) (N.le_trans _ _ _ Z Max)Safe).
- destruct(YhYa input ctxt s0 k sys head x y lower(w2n op)top bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time) (proj1 LocalAt)Ptr Max Sx MemoryCode Fetch RunD)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(_&L&_)];apply Mem;lia. }
destruct Interval as(Sy&Keys&Index&Counters&Mem).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(evaluate_invariants _ _ _ _ RunD)as(Dom&_&Byte&_).
destruct(YhVy head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Msys PathX)PL B80 AfterLog LogEnd BA ltac:(lia)Keys Index Counters Dom Byte Mem Ix Ox Lx)as(Post&Ly).
exact Post. }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(YgPj input ctxt s0 k sys x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address(w2n packet+96)D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))Cut U P AfterLog Sx(proj2(proj1 Ox)) (proj1(proj1 Ox))Lx Fetch RunD)as(Ly&PairD&Saved&Sy&Fy&Wy).
assert(Iy:Inv y).
{ pose proof Pair as(_& (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
exact(PairD buf cell dir floor packet stop eq_refl ltac:(lia)ltac:(lia)Ix). }
destruct(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(YgPk input ctxt s0 k driver sys head x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first cell D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))KeyFloor Pair Journal(proj2 Ox)Saved)as Ky.
exact(conj Iy(conj(conj Wy Fy)Ky)). }
assert(PrefixReady:forall edge,lower<=edge ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)edge ->Yrj head edge -> (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->edge<clock z ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z/\ YPa start(Yj z)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ (edge=lower ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycs y/\Live y))).
{ intros edge LeEdge Past Credit.
destruct(YgNC input ctxt s0 k beacon sys fin rv lower bs head msg D Beacon First EntryFrame SysBs U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))SlotHead)as(dst&ToDst&DstEnd&MsgFit).
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
refine(YhWM input ctxt s0 k lower edge beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address cell dir floor dst Snapshot D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0 ToDst DstEnd MsgFit LeEdge Past Credit SP Nib Digits ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap(conj Joint(conj Orders(fun _ _=>eq_refl)))_).
intros kb Kpl Stable C A SeedC.
assert(Recovered:forall a b,edge<=clock b ->YgLg head(fun x=>C x/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x)a b ->C a ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->Yaj bs tx/\Yfn bs tx msg fence first a/\ Yge a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a/\(edge<clock b ->Yya a msg)).
{ intros a b Later History Ca Ga.
pose proof Ca as(_&_&_&_&_&_&_&_&_&_& (_&_&_&_&_& (hpL&_&_&_&_&_&Limit&Bt&Tf&Fm&Mf&Fh&BsL&TsL&_) &_) &_).
assert(DispatchOrder:Yaj bs tx)by(split;[apply Yk3|];lia).
destruct(YhY5 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head a b C(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (fun x y Frame Cx Gx=>conj(Yj6 start x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb B80 AfterLog Frame Cx) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Frame Gx))Ca Ga(YgLz head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Placed RootFields L0)History)as[(pre&PathPre&OnPre&FramePre&LtPre&All)|(traceCut&TraceBound&PriorStates&PriorLogs&Loss)].
{ pose proof(YhY6 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge(clock pre)kb(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge ltac:(lia)Credit B80 AfterLog Past(fun z Pz Lz=>proj1(All z Pz Lz)) (fun z Pz Lz=>proj2(All z Pz Lz)) (fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgXX head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgXD bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder)as ReadAll.
pose proof(ReadAll pre PathPre OnPre(N.le_refl _))as ReadPre.
pose proof(Yox bs tx msg fence first(dec_clock pre)a FramePre ReadPre)as ReadA.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre a FramePre(proj2(All pre PathPre(N.le_refl _))))as GoodA.
destruct(Past pre PathPre OnPre ltac:(lia))as(_&_&JointPre).
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)a FramePre JointPre)as JointA.
refine(conj DispatchOrder(conj ReadA(conj GoodA(conj JointA _)))).
intro StrictAfter.
refine(YhY7 pre a msg FramePre _).
refine(YhY3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock pre-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr pre PathPre OnPre ltac:(lia)).
{ intros z Pz Onz Tz;destruct(All z Pz ltac:(lia))as((Cz&Gz) &GoodZ).
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj(Yox bs tx msg fence first(dec_clock z)z eq_refl(ReadAll z Pz Onz ltac:(lia)))_))))).
pose proof(Qcj.Yck head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
}
exfalso.
assert(EarlierBound:edge<traceCut)by lia.
assert(Filtered:Ygp4 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head traceCut C(YhWd bs pl tx msg head)).
2:{ destruct(Ygvf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut traceCut kb(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (YhWd bs pl tx msg head)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge EarlierBound(N.le_refl _)Credit B80 AfterLog Past PriorStates PriorLogs(fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgXX head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgXD bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder Filtered)as(ReadAll&Between).
refine(YhY4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock b)traceCut input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (N.lt_le_incl _ _ TraceBound) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr _).
{ intros z Pz Onz Tz;destruct(PriorStates z Pz ltac:(lia))as(Cz&Gz).
refine(conj Cz(conj Gz(conj(PriorLogs z Pz Tz) (conj(Past z Pz Onz ltac:(lia)) (conj(ReadAll z Pz Onz Tz)_))))).
pose proof(Qcj.Yck head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
refine(YhWl start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut Mh Fit B80 AfterLog LogLow Addr _).
refine(Ygvh bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head traceCut edge C _ Mh EarlierBound Past _).
apply YhWg;exact Between. }
refine(YhWe bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut kb cell dir floor packet stop dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)ltac:(lia)KeyGap B80 AfterLog LeEdge EarlierBound Past Credit Kpl PL Stable SP Nib(proj2(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len ToDst DstEnd MsgFit(fun x Px E=>proj2(PriorStates x Px(N.lt_le_incl _ _ E)))_).
refine(YgpK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb D U P Seen SP PL B80 AfterLog LeEdge EarlierBound Past Credit _).
refine(YgpF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb YgpC YgpG D U P Seen B80 AfterLog LeEdge EarlierBound Past(YgpH input ctxt s0 k D)_).
refine(YgpD bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Stable KeyGap B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
refine(Ygp8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Digits PL Mh B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
exact Loss. }
split.
{ intros a b q SiteA Later History Ca Ga.
destruct(Recovered a b Later History Ca Ga)as(_&ReadA&GoodA&_).
exact(conj ReadA(conj GoodA(ex_intro _ kb(conj Kpl(conj(Stable _ _ SiteA)Ca))))). }
split;[|split].
3:{ intros a b op LogDispatchSite Fetch LogDispatchBody LogDispatchBound Orig Test Pending LogDispatchSelf Missing History Ca Ga.
pose proof(YgxX start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge(N.lt_le_incl _ _ LogDispatchBound)Orig Past Credit)as AtHead.
destruct(Recovered a b(N.lt_le_incl _ _ LogDispatchBound)History Ca Ga)as(DispatchOrder&ReadA&GoodA&JointA&_).
destruct(classic(w2n op=255))as[SelfDestruct|OtherOpcode].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfDestruct in Fetch.
exact(YhSU input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA GoodA Ca). }
destruct(classic(w2n op=71))as[SelfBalance|NotSelf].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfBalance in Fetch.
exact(YhSX input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca). }
destruct(classic(w2n op=84))as[Code84|Not84].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code84 in Fetch.
exact(proj2(proj2(proj2(YhSS input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)ReadA Ca)))). }
destruct(classic(w2n op=85))as[Code85|Not85].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code85 in Fetch.
exact(proj2(proj2(proj2(YhST input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)Addr ltac:(lia)Len ReadA Ca)))). }
intros ActiveA Gb Not93 _ _.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhSQ(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(YhSR(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(YhJe(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(YhJn(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(YhJp(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(YhJq input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog Ca GoodA(proj1 ActiveA)). }
assert(NoLog:~(160<=w2n op<=164)).
{
intro Range;destruct(Missing Range)as[Heap Bad].
pose proof(YgLs start a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Ca Heap Bad)as Obs.
exact(YgLw a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1 GoodA)(proj1(proj2 GoodA))Obs). }
pose proof(proj2 Pending)as Bytes.
clear - Bytes Not84 Not85 Not93 NotSelf OtherOpcode NoLog NotQuiet NotPaid.
change(List.In(w2n op) (71::84::85::93::160::161::162::163::164::240::241::242::244::245::250::255::nil)%list)in Bytes.
cbn[List.In]in Bytes;repeat destruct Bytes as[CodeByte|Bytes];try contradiction;lia. }
- intros x y Ax Done R T Orig FOrigin Other Go History Cx(Ix&Ox) (Sx&Lx).
destruct(Recovered x y(N.lt_le_incl _ _ T)History Cx(conj Ix Ox))as(KeyOrderX&ReadX&LogsX&_&ClearX).
pose proof FOrigin as(pre&Pr&On&FrameFin&CutFin&BeforeFin).
pose proof(Past pre Pr On ltac:(lia))as Earlier.
pose proof(YhYE input ctxt s0 k lower sys head pre x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Ax)U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))KeyOrderX(proj1 Fences) (proj2 Fences)Fit LogLow Addr FrameFin BeforeFin(conj Ix Ox)Lx Cx Earlier ReadX(ClearX T)LogsX y)as Create.
assert(RetSites:YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y).
{ destruct(Yg9s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x start(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x FrameFin(conj(proj1(proj2(proj2 Earlier))) (proj1(proj2(proj2(proj2 Earlier)))))) (YtZ start pre x FrameFin BeforeFin(proj1(proj2 Earlier))))as(J&Links).
exact(YhYq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ReadX(YRL x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)Links(YhYr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb x y Create)). }
destruct Orig as(z0&z&Pz0&Oz0&IterZ&Oz&_&ZFrame&ZTime&_).
pose proof(Qbp.prefix_next head z0 z Pz0 Oz0 IterZ)as Pz.
destruct(Past z Pz Oz ltac:(lia))as(SepZ&BankZ&_).
pose proof(YtZ start pre x FrameFin BeforeFin(proj1(proj2 Earlier)))as SelX.
destruct(Yg9U head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Yg9l head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y FrameFin SelX Sx(proj1(proj1 Ox))Lx(proj1 Earlier) (YhYb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y z Pz Oz ZFrame ZTime SepZ BankZ RetSites)))as((Gy&_) & [Stop|Ay]).
{ contradiction. }
split;[|exact Gy].
exact(YgWo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y(path_mapped _ _ _ _ Mh Ax)(conj Ix Ox)Lx Fit B80 AfterLog LogLow Addr Done R Go(proj1 Fences)(proj2 Fences) (ex_intro _ pre(conj FrameFin(conj BeforeFin Earlier))) (proj1 Ay)Cx(YhY9 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ReadX(ClearX T)Create)).
- intros x y op Hit Fetch RunD TimeD Origin No SnapshotX Cx(Ix&Ox) (Sx&Lx).
assert(LocalXY:LocalDispatch x y).
{ split.
- exact(YgxX start head x y lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge ltac:(lia)Origin Past Credit).
- destruct Origin as(pre&next&Pr&On&Iter&OnNext&_&FrameY&ClockY&_).
exact(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock next)y FrameY(proj2(proj2(Past next(Qbp.prefix_next head pre next Pr On Iter)OnNext ltac:(lia))))). }
exact(FullDispatch x y op Hit Fetch No RunD ltac:(lia)Ix Sx Ox Lx LocalXY SnapshotX). }
  assert(ByCut:YhD5 start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z)lower).
{ intros edge LeEdge Past Credit;split.
2:{ intro Snap.
assert(OrderX:Yaj bs tx).
{ pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
split;[apply Yk3|];lia. }
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhWJ input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb&Kpl&Stable&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
  assert(BothSteps:YhEN start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhDs/\ YhD7 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YhDs head edge).
{ refine(YhQ5 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address edge input ctxt s0 k sys lower D eq_refl Mstart Mh U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))PL B80 AfterLog LogEnd BA ltac:(lia)KeyGap Addr ltac:(lia)Len OrderX Fit LogLow(proj1 Fences) (proj2 Fences)LeEdge InputFloor Past Credit(match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_).
intros z Pz Onz Tz;destruct(Snap z Pz Onz Tz)as(Gz&ReadZ&GoodZ&KeysZ).
refine(conj Gz(conj(Past z Pz Onz Tz)(conj ReadZ(conj _(conj(Credit z Pz Onz Tz)(conj GoodZ KeysZ)))))).
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcj.Yck head z Pz))ltac:(lia)). }
destruct BothSteps as(PacketStep&Reads).
pose proof(YhEO start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib LogEnd BA ltac:(lia)KeyGap B80 AfterLog eq_refl(proj1 Fences) (proj2 Fences)LeEdge Past Credit Snap PL PacketStep)as Post255.
assert(Packet84:YhEK start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhDM).
{ refine(YhZV start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib ltac:(lia)BA ltac:(lia)KeyGap B80 AfterLog Addr ltac:(lia)Len LeEdge Past Credit _ PL Post255).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&Pack&KeysX).
refine(conj Gx(conj Targets(conj Pack(conj _ KeysX)))).
intro Tick.
refine(YhY3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)OrderX Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(Snap z Pz Onz ltac:(lia))as(Gz&ReadZ&GoodZ&kbZ&_&KeyZ&Cz).
pose proof(Qcj.Yck head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
clear kb Kpl Stable.
assert(PacketsAt:YhD2 start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ pose proof(YhYW start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj(proj2(proj1(proj2 Gx)))KeysX)) (proj1(proj2(proj2(proj1 Pair))))Packet84)as PacketRest.
refine(YhEL start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit _ PacketRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout).
exact(conj(proj2(proj1(proj2 Gx))) (conj Targets(ex_intro _ kb Layout))). }
split;[exact PacketsAt|].
pose proof(YhYt start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys edge D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P AfterLog B80 KeyGap Sponge LeEdge Past Credit(fun x Pr On Lt=>proj1(proj2(proj2(Snap x Pr On Lt))))PacketsAt)as WritersAt.
pose proof(YhDu input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL LogEnd BA ltac:(lia)eq_refl(proj1 Fences) (proj2 Fences) (fun y Pr On T=>proj2(PathAt edge LeEdge WritersAt y Pr On T))LeEdge Past Credit Snap Reads)as Read255.
pose proof(YhDr input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read255)as Read85.
pose proof(YhDo input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read85)as Read84.
pose proof(YhDO input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout);exact(conj(proj2(proj1(proj2 Gx))) (ex_intro _ kb Layout)))Read84)as ReadRest.
refine(YhD9 input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge OrderX LeEdge Past Credit _ ReadRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_).
exact(conj(proj2(proj1(proj2 Gx)))Targets). }
intros z Pr On Lt.
destruct(proj1(PrefixReady edge LeEdge Past Credit)z Pr On Lt)as(Gz&Sn&_).
exact(conj Gz Sn). }
assert(Paid:Funded).
{
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
assert(MsgLow:w2n msg+176<=scratchStart).
{ destruct(proj1 Joint)as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yaj bs tx)by(split;[apply Yk3|];lia).
pose proof(YhD6 start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower cell dir floor stop(fun z Data=>Data)ByCut)as PaidCut.
pose proof(YhCy start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP KeyGap DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))PaidCut)as LaunchSteps.
pose proof(Yh89 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))LaunchSteps)as WriterSteps.
pose proof(Yh86 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib DispatchOrder Fit LogLow Addr(proj1 Fences)(proj2 Fences) (fun z Data=>conj(proj1 Data)(conj(proj1(proj2 Data))(proj1(proj2(proj2 Data)))))WriterSteps)as CleanupSteps.
pose proof(Yh7A start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower Fit MsgLow B80 AfterLog LogLow Addr(fun z Pr Data=>conj(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Seen(Qcj.Yck head z Pr))) (conj(proj1 Data)(proj1(proj2(proj2 Data)))))CleanupSteps)as StoreSteps.
refine(Yh74 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)_ lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib PL B80 KeyGap AfterLog ltac:(lia)BA U P _ StoreSteps).
intros z(Gz&Readable&_&Layout).
split;[exact(proj1(proj2 Readable))|split;[|exact Layout]].
exists cell,dir,floor,packet,stop;split;[exact Gz|lia]. }
assert(Resolve:(forall x y,reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->Yeum head x y ->~Yev3 x ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->(Funded ->YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y) ->Yg9T head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y)).
{ intros x y Ax Done R TimeY Origin Other Ix Sx Ox Lx SnapshotAt.
destruct(Coupled(or_intror Paid))as(Pack&_).
pose proof(PathAt lower(N.le_refl _)Pack)as Prefixes.
pose proof Origin as(pre&Prefix&On&Frame&Cl&CutX).
destruct(Prefixes pre Prefix On(N.le_trans _ _ _ TimeY Cl))as(Sep&Bank).
pose proof(YtZ start pre x Frame CutX Bank)as Selected.
exact(Yg9l head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y Frame Selected Sx(proj1(proj1 Ox))Lx Sep(YhYZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y endrun ret lower(proj1 Mh)Drive Ax Done R TimeH Prefixes(SnapshotAt Paid))). }
assert(Ready:Funded ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycs y/\Live y)).
{ intro Steps;destruct(FundedPast Steps)as(Past&Credit).
exact(proj2(PrefixReady lower(N.le_refl _)Past Credit)eq_refl). }
assert(Complete:forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x -> (Inv y/\driver_orders bs pl bo msg tx head y) /\Ycs y/\(~YeuU x ->Live y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx.
split;[exact(FullDispatch x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx(FullLocal x y Hit RunD Paid) (proj1(proj1(Ready Paid))x Hit))|].
destruct(proj2(Ready Paid)x y Hit RunD)as(Sy&Ly);exact(conj Sy(fun _=>Ly)). }
destruct(Restore(fun x y Ax Done R TimeY Origin Other Ix Sx Ox Lx=>Yg9U head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Resolve x y Ax Done R TimeY Origin Other Ix Sx Ox Lx(fun Steps=>YhYs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y(proj2(proj1(Ready Steps))))))Complete)as(EndInv&Pub& (Order&Fields) &Early&Observed&Returned).
split;[exact Early|split].
{ intros h z r SeenH CallH.
assert(h=head)by exact(YYb sys h head(proj1 Msys)SeenH(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))).
subst h;rewrite Drive in CallH;injection CallH as _<-;exact Observed. }
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBufPrep.
pose proof Prior as(_& (iP&hP&kP&jP&hdP&tP&_&_&_&_&_&_&_&BAP&_) &_).
pose proof(JournalBound log Journal)as EnvLogPrep.
pose proof(Yhgp input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv after msg tx log buf floor tab D Beacon First EntryFrame U P Time Run Pair Cell At Msg Warm Journal Geo Sponge ltac:(pose proof Prior as((_&PLow&PL&_) &_);lia)KeyGap ltac:(lia) (YyX _ _ _ _ _ _ Empty InitBand)BandSnap)as PrepBand.
assert(Below:w2n buf<=scratchStart).
{ destruct Group as(h&os&fs&ws&_&_&Max&_&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max;pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo);lia. }
assert(Tlaunch:lower<=clock launch)by(pose proof(Y34 _ _ _ _ Head);pose proof(evaluate_clock _ _ _ _ Drive);lia).
destruct(FundedPast Paid)as(ScanPast&ScanCredit).
pose proof(proj1(PrefixReady lower(N.le_refl _)ScanPast ScanCredit))as ScanReady.
assert(BandReady:YgA head bs tab ->Ye3 head bs(YCW buf) ->YpH head endrun bs tab log buf/\Ye3 endrun bs(YCW buf)).
{ intros Em Snap.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBuf.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo)as BufTx.
pose proof Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(JournalBound log Journal)as EnvLog.
assert(BsLow:88<=w2n bs)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose proof(Yhcd head bs tx msg fence first _ buf HeadGroup Orders ltac:(pose proof Em as(_&_&Bt&Tk);lia)ltac:(lia)ltac:(lia)Snap)as Extra.
apply(YhgB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab endrun ret lower Mh Drive TimeH Fit BsLow ltac:(lia)ltac:(lia)ltac:(lia)AfterLog Addr Em Extra).
- intros x Pr On Lt;exact(proj2(proj1(Ready Paid))x Pr On).
- intros x y Pr On Step Again Lt Ix.
pose proof(evaluate_clock _ _ _ _ Step)as Txy;change(clock y<=clock x-1)in Txy.
destruct(ScanPast x Pr On ltac:(lia))as(_&_&JointX).
destruct JointX as(_& (ev&rec&_&_&Fr&Bound&Gap&St&_) &_).
assert(Plx:Ycs x)by(exists ev,rec;exact(conj Fr(conj Bound(conj Gap St)))).
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(Qcj.Yck head x Pr)as Loop.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Seen Loop) (while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as InDriver.
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as DigitsBand.
destruct(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as(_&KeyFloorBand).
pose proof Pair as((_&_&PLBand&_) &_).
assert(FundingBand:YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ exists lower,x;split;[lia|split;[exact Pr|split;[exact On|split;[lia|exact(conj eq_refl(conj ScanPast ScanCredit))]]]]. }
destruct(ScanReady x Pr On ltac:(lia))as((_& (WarmX&FieldsX) &_) & (ReadBandX&GoodLogX&kbX&LowX&KeyX&LayoutX) &_).
destruct(ScanPast x Pr On ltac:(lia))as(SepX&BankX&LiveX).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&NibBand&SPBand&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1(ScanReady y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt))as PostBand.
destruct(proj1(proj1 PostBand))as(stopB&_&_&_&HpB&AlB&LimB&_).
destruct(ScanPast y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt)as(_&_&JointY).
destruct JointY as(_& (evY&recY&_&_&FrY&BoundY&GapY&StY&_) &_).
assert(Ply:Ycs y)by(exists evY,recY;exact(conj FrY(conj BoundY(conj GapY StY)))).
destruct(proj2(proj1(Ready Paid))x Pr On)as(GxBand&LiveBand).
assert(OrderBand:Yaj bs tx)by(pose proof(proj1(proj1 GxBand))as(hpX&_&_&_&_&_&MaxBand&LimX&BtX&TfX&FmX&MfX&FhX&_);split;[apply Yk3|];lia).
assert(SafeBand:Yya x msg).
{ assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhWJ input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PLBand B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb0&Kpl&Stable&_).
rewrite(Stable _ _ Loop)in KeyX;injection KeyX as<-.
refine(YhY3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb0(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart DigitsBand PLBand SPBand Kpl NibBand ltac:(lia)BA ltac:(lia)OrderBand Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(ScanReady z Pz Onz ltac:(lia))as(Gz& (ReadZ&GoodZ&kbZ&_&KeyZ&Cz) &_).
pose proof(Qcj.Yck head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(ScanPast z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(ScanCredit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
pose proof(Yhfn input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand(proj1 Fences) (proj2 Fences)Fit LogLow Addr GxBand LiveBand LayoutX(ScanPast x Pr On ltac:(lia))ReadBandX SafeBand GoodLogX Em ltac:(lia)ltac:(lia) (Yhg4 input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand Em BsLow KeyGap ltac:(lia)ltac:(lia)Fit Addr))as FinishBand.
pose proof(YhfS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Ply Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr Em(Yhff head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab start x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr(proj1 Fences) (proj2 Fences)Em SepX BankX LiveX ReadBandX FinishBand))as CleanupBand.
pose proof(YhfM input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)CleanupBand)as NoCreate.
pose proof(Yhek input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoCreate)as NoPaid.
pose proof(YheZ input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand(ex_intro _ stopB(conj HpB(conj AlB LimB)))ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoPaid)as NoQuiet.
pose proof(YheK input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)GoodLogX ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoQuiet)as NoDestruct.
pose proof(Yhe0 input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoDestruct)as NoSstore.
pose proof(Yhdm input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoSstore)as NoSload.
pose proof(Yhda input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))BsLow Em KeyGap ltac:(lia)ltac:(lia)NoSload)as NoCopy.
pose proof(YhdP input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoCopy)as NoBalance.
pose proof(Yhg6 input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge FieldsX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ReadBandX Em KeyGap ltac:(lia)ltac:(lia)NoBalance)as NoSelf.
pose proof(Yhg9 start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand ltac:(lia) (proj1(proj1 GoodLogX))Em ltac:(lia)NoSelf)as NoLogs.
pose proof(YhdF input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab kbX D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P Cut ltac:(lia)AfterLog FieldsX KeyX LowX PLBand LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em ltac:(lia)NoLogs)as RestBand.
pose proof(Yhd6 input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand DigitsBand KeyFloorBand PLBand Sponge Plx Em KeyGap ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)ltac:(left;left;apply active_key_region)RestBand)as WritersBand.
exact(Yhd1 input ctxt s0 k head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf D Inside(path_mapped _ _ _ _ Mh Loop)Plx Em ltac:(lia)ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)Step Ix WritersBand). }
destruct(YhgF input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf D U P Root At Child Visit Call Active Quiet Head Tlaunch E ltac:(pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);destruct Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_);lia)Below(YyX _ _ _ _ _ _ Empty InitBand)PrepBand BandReady)as(KeptBand&RowBand).
pose proof Pair as(_& (idxB&hpB&kbB&jB&hdrB&tabB&_&_&_&_&_&_&_&BAend&_) &_).
destruct(Yhcg sys after tailfin bs pl rows n bo arr tx log buf cell dir floor msg fence first _ env tab Geo BAend(JournalBound log Journal)Room Empty EndInv InitBand KeptBand RowBand)as(K24&Kenv&Slab&Bound&Em).
pose proof(YhS8 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg D Out Site U P Time Run Pair Cell At Msg Child)as PM.
assert(LowBo:w2n bo+88<=w2n msg).
{ pose proof Prior as(_& (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 EndInv)as(_&_&_&_&_&_&_&_&TX&FM&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
assert(K32:memory tailfin(bo+n2w 32)%w=memory after(bo+n2w 32)%w).
{ apply KeptBand;left.
pose proof(JournalBound log Journal).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo).
rewrite Yq by(pose proof(w2n_lt msg);lia);lia. }
split;[|split;[split|exact(PM env ltac:(lia)Kenv)]].
2:{ exact(PM(bo+n2w 24)%w ltac:(rewrite Yq by(pose proof(w2n_lt msg);lia);lia)K24). }
2:{ exact(PM(bo+n2w 32)%w ltac:(rewrite Yq by(pose proof(w2n_lt msg);lia);lia)K32). }
assert(Clear:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YgxK x packet).
{ apply(YgxN start head bs pl rows n bo arr tx log buf address msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop lower);[|exact Len| |].
- destruct(YhWF after head(proj1 Ma)(reached_trans _ _ _ _ _ _ Visit Head))as(post&Prepared).
destruct(Ygzq input ctxt s0 k lower beacon sys fin rv after post launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Prepared Visit Call Head Drive Active Quiet Group)as(ws&lo&hi&item&_&_&_&_&Cache&_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TF&FM&_).
exact(YgxL head bs packet ws item Cache ltac:(lia)).
- intros x Pr On Lt;destruct(ScanReady x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj(path_mapped _ _ _ _ Mh(Qcj.Yck head x Pr)) (conj(proj1(proj1 Gx))(ex_intro _ kb Layout))).
- intros x y Pr On Step Again Lt.
pose proof(evaluate_clock _ _ _ _ Step)as Ck;change(clock y<=clock x-1)in Ck.
destruct(ScanReady x Pr On ltac:(lia))as(Gx&Sx&_).
destruct(ScanReady y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt)as(Gy&Sy&_).
intros ClearX Header NoCache.
destruct Sx as(ReadX&GoodX&kb&Kpl&KeyX&LayoutX).
destruct Sy as(_&_&kb2&_&KeyY&LayoutY).
pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (YR,dec_clock x) (YN _ _(proj1 Mh)_ _(Qcj.Yck head x Pr))eq_refl _ _ Step)as StableKey.
change(FLOOKUP(globals y)YeE=FLOOKUP(globals x)YeE)in StableKey.
rewrite StableKey,KeyX in KeyY;injection KeyY as<-.
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hpScan&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(OrderScan:Yaj bs tx)by(split;[apply Yk3|];lia).
refine(YgzO start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb input ctxt s0 k sys lower x y Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib LogEnd BA ltac:(lia)OrderScan Len Fit B80 AfterLog Addr Pr On Step Again _ LayoutY(ScanPast y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt)LogLow(proj1 Fences)(proj2 Fences)ltac:(lia)ScanPast ScanCredit Gy ClearX NoCache).
refine(conj LayoutX(conj Gx(conj GoodX(conj(ScanPast x Pr On ltac:(lia))(conj ReadX(conj _(conj(ScanCredit x Pr On ltac:(lia))KeyX))))))).
exact(Qcc.Yme start x Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcj.Yck head x Pr))ltac:(lia)). }
assert(BothExit:Yh32 tailfin bs pl rows n bo arr tx log buf msg fence first packet/\ exists ep fin0,mapped ep/\Yh3Q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\ evaluate(YoO,ep)=(None,fin0) /\Yj tailfin=Yj fin0).
{ apply(Yh3U start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr);[|intros x Pr On Lt ws item C b0 len(Seg&_);exact(Clear x Pr On Lt ws item C b0 len Seg)].
intros x Pr On Lt;destruct(FundedPast Paid)as(Past&Credit).
destruct(proj1(PrefixReady lower(N.le_refl _)Past Credit)x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj Gx(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(ex_intro _ kb Layout))). }
destruct BothExit as(ExitCache&Selected).
destruct(Build Selected EndInv Pub(conj(conj(or_intror Slab)(conj Bound Em))Order)Fields)as(b&final&hp&outer&sources&R&Done&Frame&Dir&Nil&SafeRows&Close).
destruct(Yh4U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin before a2 f2 b2 child c2 packet p2(proj1 Msys)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(DomPub&BytePub&KeepPub&KeysPub).
assert(ExitIndex:YcB tailfin bs).
{ apply(Yhgq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr).
intros x Pr On Lt.
exact(conj(proj1(ScanReady x Pr On Lt))(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(proj2(proj2(ScanPast x Pr On Lt))))). }
pose proof(Yhgr tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub ExitIndex)as AtBuilder.
enough(Joined:mark_cache_ready start sys mark bs arr packet/\YNZ sys fin rv bs pl rows n bo arr cell/\linked_beacon_return before fin bs/\(forall a,scan_words start pl bo a ->memory mark a=memory before a))by(split;[exists before,mark,packet;exact(conj Tail(conj Name(conj Inc(proj1 Joined))))|split;[exact(proj1(proj2 Joined))|split;[exact(proj1(proj2(proj2 Joined))Sponge AtBuilder)|exists before,mark;exact(conj Tail(conj Inc(proj2(proj2(proj2 Joined)))))]]]).
apply Close.
pose proof(Yh33 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop dir(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub(Yh34 sys after tailfin before child Msys At Child Tail)ExitCache)as SeedData.
split;[left;left;reflexivity|].
split;[exact(Yh2w before b bs pl tx msg fence first _ Frame SeedData)|].
intros Registered.
split;[exact(YhZa tailfin before b bs pl rows n bo arr tx log buf msg fence first packet sources ExitCache SafeRows(proj1(proj2(proj1 Prior)))ltac:(pose proof(proj1 EndInv)as(h0&_&_&_&_&_&_&Bt&Tf&Fm&_);lia)ltac:(pose proof(w2n_lt stop);lia)DomPub BytePub KeepPub(Yh34 sys after tailfin before child Msys At Child Tail)Frame)|].
intros mid Mid Loop Good.
intros u X Hit State Headers LoopU Workspace Cache ScanKB ScanIx.
assert(Here:reached sys_body sys YaY before).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R Mid)))as ToMid.
destruct(proj1(proj1 State))as(Y&_&_&_&SourcePeers&Prot).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof(YetH sys bo arr pl rows n bs cell Pair)as((_&_&PL&_) & (idx2&h2&key2&j2&hdr2&tab2&_&_&J2&_&_&_&EndLog&BA&_) &_).
rewrite Journal in J2;injection J2 as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YeN1 start mid u(proj1 Mstart)ToMid Hit)as(call0&addr0&slot0&_&_&_&Addr0&_).
destruct Cache as(LowPl&ws&item&W&Data&High).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybf mid _ _(YN _ _(proj1 Mstart)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
pose proof(Yh4Z u ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item LoopU Data World(fun _=>High))as BodyData.
split.
2:{ intros dst val RunIdx Post Wt RowsT.
exact(YhcX input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item val dst D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_buffer_alignment _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU Headers Data World BodyData RunIdx High Post mid W). }
refine(Yh22 start mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources(proj1 Mstart)ToMid Hit ltac:(change(w2n YG)with 2701132496 in Sp;lia)LoopU Prot _).
exact(Yh28 input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_storage_key_bound _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU(conj Headers BodyData)).
Qed.
Theorem Yhgt input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yf0S sys lower pl bo/\(beacon_mark_cache start sys bs arr/\YNZ sys fin rv bs pl rows n bo arr cell/\YcB fin bs) /\ (YNk start sys lower(bo+n2w 24)%w/\YNk start sys lower(bo+n2w 32)%w) /\YNk start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhgs input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A&_& (M&J&L&_) &Rest).
exact(conj A(conj(conj M(conj J L))Rest)).
Qed.
Theorem Yhgu input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yf0S sys lower pl bo/\(YNZ sys fin rv bs pl rows n bo arr cell/\YcB fin bs) /\ (YNk start sys lower(bo+n2w 24)%w/\YNk start sys lower(bo+n2w 32)%w) /\YNk start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhgt input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A& (_&J) &Rest).
exact(conj A(conj J Rest)).
Qed.
Theorem Yhgv input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yf0S sys lower pl bo/\YNZ sys fin rv bs pl rows n bo arr cell/\ YNk start sys lower(bo+n2w 24)%w/\YNk start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhgu input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A& (C&_) & (P24&_) &E).
exact(conj A(conj C(conj P24 E))).
Qed.
End QcD6.
Module QcD7.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QfF.
Import extra.
Import option.
Import Qcb Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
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
Import Qb1H.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
    Lemma catalog_same_frame {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->w2n hp<=w2n Yy) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros Ms Me Ge De Be Hb Ct.
pose proof Ct as(_&_& (hp&_&_&_&_&H&_) &_).
apply(YeAh s t bo arr pl rows n bs cell hp hp Ms H); [unfold Yn in*;rewrite Ge;exact H|split;[lia|exact(Hb hp H)]|exact De|exact Be|intros a _ _ _;now rewrite Me|intros k _;now rewrite Ge|exact Ct].
Qed.
  End QcD7.
Module QcD8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD QjU Qb2 Qb6j QaJ QbAS Qbv Qdr QZ Qaa Qap Qat Qab QJ QT Qes.
Open Scope N_scope.
Lemma Yhgw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak child:Ydg s bs pl rows n bo arr tx log builder msg fence first ->YH child ->Ybi s child msg ->Yl s msg 152=Word first ->Yl s msg 160=Word ak ->YeB s first ->YeB s ak ->w2n first+88<=w2n ak ->exists hp a b,YfF s hp child a b/\w2n bs<=w2n(Yo a) /\w2n bs<=w2n(Yo b).
Proof.
intros Group Fr Links AA AK Ea Ek Order.
pose proof Group as(hp&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Top&First&_).
assert(A:load_table(memory s)msg 152=first)by(unfold load_table;unfold Yl in AA;now rewrite AA).
assert(K:load_table(memory s)msg 160=ak)by(unfold load_table;unfold Yl in AK;now rewrite AK).
destruct(YewJ s bs pl rows n bo arr tx log builder msg fence first hp(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Group)H ltac:(now rewrite A)ltac:(now rewrite K))as(other&G).
destruct(Yf6q s hp msg child other G Fr Limit(proj1 Links)(proj2 Links))as(a&b&R).
exists hp,a,b;split;[exact R|];pose proof R as(Pa&Pb&_).
rewrite Pa,Pb,(proj1 Links),(proj2 Links),A,K;lia.
Qed.
Lemma Yhgx {F}(s x:state 64 F)child rec:Yhs s child ->YH child ->w2n rec+104<=w2n child ->globals x=globals s -> (forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr) ->Yhs x child.
Proof.
intros(base&height&cap&fp&top&Ptr&Height&Cap&Rest)Fr Gap Gl Keep.
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(W:forall off,off<=232 ->Yl x child off=Yl s child off).
{ intros off Bound;unfold Yl;apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists base,height,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End QcD8.
Module QcD9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar6 QiK Qil Qdg QHK Q0u QyN Qch Qap QZ QG QJ QT.
Import QcS Qar QcK Q17.
Open Scope N_scope.
Import Q17.
Definition Yhgy {F}(start en:state 64 F):Prop:=forall ev msg a,reached QG.entry_call start Ya4 en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->YH ev ->Yer ev ->scratchStart<=w2n a ->Yhy en ev a ->YZ en ->YeK(w2n a)(globals en) ->forall cell,w2n a<w2n cell ->YdyS ev cell ->YdyV en cell.
End QcD9.
Module QcDA.
Import Qas QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU QaS ProtectedGlobal.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qa5 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Import lemmas.
Import Qaw QZ QU Qaa Qdf Qac QhI Qan Qcw QgP Qag QbY Qab Qat Qcd QfS Qa9 QcH Qau.
Import alignment.
Import QbO QbE Qcx Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import Qwo Qkt QaiF Qjp QvK.
Import Qcd.
Import Qb3 Q0d QacP QF0.
Import QgY QadO.
Import Qaj6 Qaj7 Q6X QadP Qaj8 QFM QGZ Qaa QacT Qaiz QBp QjU Qb2 Qbv Qbk Qco QacV QJy QaJ Qx5 Qaj0 Qaj1 Qaj2 Qaj3 Qacs Qacr Qacu Qacw Qaiq QJN QbO QaD.
Import QN QT QJ Qaf QaM Qag Qdc QU QaS ProtectedGlobal.
Import QG QQ QY QgW Qhy QaX Qa5 Qae Qad Qac Qah QaT QaL Qaw QZ Qan Qdf QbY.
Import QhW Qh9 Qc1 Qc7 QiP Qbj QkI QbX Qy0.
Import QR2 QZi Qln.
Import Q2i Qacd Qaco QD1 Qacp.
Import Qat Qdw Qhl QbE Qbe Q6a QcH Qau QW5 QDS Qba QO5 QFe QCh Qig Qbr Qm6 QacU Q6W QacX QacZ Qaca Qch Qap Ql4 Q2D QMR Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH QfF.
Import FrameIterationWork Qgk.
Import QUk QgM.
Import asm.
Import QbX QOm Qq9 QkI Qr7 Qbe.
Import ffi.
Import QAw QeG Qww Qa7 Qa2 Qa3 QiB Qdx.
Import QHK QyN QZJ QaN5.
Import QcU Qfu Qks Qcw QaS Qb3 Q6a Q7f QOm QDF QMR Q9p Qcu QFM QoG Qln QjU Qb2 Qx5 Qbv.
Import Qaca Q2i Qaj6 Qb17 Q6g QaU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yhgz input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(block_lookup_tail,st))) ->Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtL&Read&Exit)].
- change(memory(Yj last)target=memory st target);now rewrite Eq.
- assert(MarkG:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd40 en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ Site AtL)as AtW;pose proof(YaP _ _ _ _ AtL)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y6U start sys target M(Yaa _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yaf _ _(proj1 nibble_key_checked)YEb post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YkW before done_ target rv(YN _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yj last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yj before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yj en)target=memory st target);now rewrite Entry|left;unfold YbE;right;right;right;right;right;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
  Theorem Yhh0 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(block_lookup_tail,st))) ->YaV last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtL&Read&Exit)].
- change(YaV(Yj last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd47 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ Site AtL)as AtW;pose proof(YaP _ _ _ _ AtL)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7H input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaV(Yj last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
  Theorem Yhh1 input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate((Yh guestFn_ext_code_of),ex))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Ycu2 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd45 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaV result bs tx msg fence first owns).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd45 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yhh0 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read(N.le_trans _ _ _ Time(YaP _ _ _ _ Where)))as End.
change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd7K lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaV(Yj ef)bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
  Theorem Yhh2 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yki,warmed))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhh1 input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(reached_trans _ _ _ _ _ _ At Entry)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Entry))G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
  Theorem Yhh3 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV last bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory last a=memory st a) /\ (forall a,YO1 start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yj last)a=memory st a);now rewrite Eq].
change(YaV(Yj last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd46 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd7H input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaV(Yj last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YJQ owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yj before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yj en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YVH _ _ _ Obs))).
*exact(Yd7q input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
-- unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd7l input ctxt s0 k sys before done_ lower hp bs a rv D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
  Theorem Yhh4 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV last bs tx msg fence first owns/\forall a,YlO dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(Yhh3 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
  Theorem Yhh5 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->YfF st floor child a b ->Ybi st child msg ->YH child ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->(forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaN,dispatch))) ->exists hp,YfF last hp child a b/\Ybi last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yhh4 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybi last child msg)by(apply(YdaO st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(YqK _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(Yi5 st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yi5 st en _ _ _ _ Entry R)as Ren.
pose proof(YoC st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdBn en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YGI en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdBl en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd46 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdBW en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(YoC fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(Yi5 fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdBn before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YGI before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdBm input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(Yi5 done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
  Theorem Yhh6 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory ef a=memory ex a) /\ (forall a,YO1 start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd44 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>YlO dispatch msg a \/YO1 start bs a).
assert(Obs:forall a,protected a ->YJQ owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YVH _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit].
change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd44 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yhh3 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd7J lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd6a lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (YpP lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaV(Yj ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yj ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yj mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YVH _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd8C input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a D(reached_trans _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd7k _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
  Theorem Yhh7 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\forall a,YlO dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(Yhh6 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
  Theorem Yhh8 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->YfF ex floor child account storage ->Ybi ex child msg ->YH child ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->(forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists top,YfF ef top child account storage/\Ybi ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yhh7 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef&We).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(Lef:Ybi ef child msg)by(exact(YdaO ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord We Links)).
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yi5 ex mark _ _ _ _ Entry R)as Rm;pose proof(YoC ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YdaQ mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&La&ha&Ra).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:YaV result bs tx msg fence first owns/\Ybi result child msg/\exists h,YfF result h child account storage).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(YoC after result _ _(f_equal(@memory _ _)Hit)La)(ex_intro _ ha(Yi5 after result _ _ _ _ Hit Ra))).
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(YdaQ m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(Yi5 after m _ _ _ _ Fm Ra)(YoC after m _ _(f_equal(@memory _ _)Fm)La)(or_introl eq_refl)A Fit Query W)as(G3&Lz&hz&Rz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(reached_trans _ _ _ _ _ _ LocalSite Where)as At.
destruct(Yhh5 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl&Rl&Ll).
pose proof(proj1(Yhh4 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(YoC last result _ _(f_equal(@memory _ _)Final)Ll)(ex_intro _ hl(Yi5 last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr&Lr&hr&Rr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YdBn result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(YGI result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&R').
assert(Eq:hp=h')by(change(Yn result hp)in H;unfold Yn in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(Yd8C input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup addr D(reached_trans _ _ _ _ _ _ Sys Site)Matched Above)).
pose proof(Yda7 result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:Ybi lookup child msg).
{ refine(YdaO result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr[(Low&End)|(Above&_)];[apply Old;lia|exact(High addr Above)]. }
destruct(YdaR lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top&Rc).
exists top;exact(conj(Yi5 codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
  Theorem Yhh9 input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YfF warmed floor child account storage ->Ybi warmed child msg ->YH child ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->(forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\exists top,YfF post top child account storage/\Ybi post child msg.
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhh7 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(Yhh8 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)child floor account storage D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap) (Yi5 warmed ex _ _ _ _ eq_refl Rows)Links Fr Fa Fb Ord Call)as(top&R&L)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exists top;split;[eapply(Yi5 ef);[reflexivity|exact R]|exact L]]]]].
Qed.
  Theorem YhhA input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YO1 start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhh6 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
  Theorem YhhB input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\forall a,YlO dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(YhhA input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post&last&Visit&Return&Frame&Ready&Keep&_).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
  Theorem YhhC input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->Yl en child 112=Word msg ->FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child) ->YH child ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YfF gate floor child a b ->Ybi gate child msg ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->(forall f,f=168 \/f=176 ->YgY en(child+n2w f)%w) ->evaluate(Yf1,gate)=(YdZ raised rv,ended) ->exists hp acc,YfF ended hp child acc b/\Ybi ended child msg.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Ev Fr G Order Floor Rows Links Fa Fb Ord Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ Guard)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u h acc,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->Ydg u bs pl rows n bo arr tx log builder msg fence first ->YfF u h child acc b ->Ybi u child msg ->exists hp,YfF ended hp child acc b/\Ybi ended child msg).
{ intros u h acc At End Gu Ru Lu;exact(YdaA start en u ended lower child bs tx msg fence first base rv pl rows n bo arr log builder h acc b Ms(Yaa _ _ _ D)U P Root Ev0 Cells Fr Link At Reg Gu End Tm(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Gu)Ru Lu Ord). }
destruct(YJM gate ended raised rv bs tx msg fence first base M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(-> &Next&End);destruct(Finish gate floor a(reached_trans _ _ _ _ _ _ Guard Next)End G Rows Links)as(h&R&L);exists h,a;auto. }
pose proof(path_mapped _ _ _ _ M At)as Mc.
destruct(YGI gate bs pl rows n bo arr tx log builder msg fence first child floor a b(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ G)Rows(proj1 Links)(proj2 Links))as(h&H&_&Lim&Rh).
pose proof Obs as(Ptr&GcGl&_);assert(E:h=key)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
pose proof G as(h&_&_&_&Ph&_&_&_&_&_&MsgEnd&Bound&_).
assert(E:h=key)by(change(Yn gate h)in Ph;unfold Yn in Ph,Ptr;rewrite Ph in Ptr;now injection Ptr);subst h.
pose proof Gc as(h&_&_&_&Hp&Ah&Hi&_).
assert(Hc:Yn copied stop)by(unfold Yn;rewrite GcGl,FLOOKUP_UPDATE;reflexivity).
assert(E:h=stop)by(change(Yn copied h)in Hp;unfold Yn in Hp,Hc;rewrite Hp in Hc;now injection Hc);subst h.
assert(Rc:YfF copied key child a b)by(exact(Yda8 gate copied key key stop child a b Rh(N.le_refl _)Fr ltac:(lia)Obs ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbk.reached_byte_order _ _ _ _ At))).
pose proof(Yda9 gate copied msg child key stop Links Fr ltac:(lia)ltac:(lia)Obs)as Lc.
destruct raised.
- change(end_arm=ended)in Same;subst end_arm.
pose proof(Yd7W copied last rv(proj1 Mc)Tail)as Data.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(f_equal fst Data:memory last=memory copied)as Mem.
exists key,a;exact(conj(Yi5 last ended _ _ _ _ Exit(child_rows_data copied last _ _ _ _ Mem Dom Byte Rc))(YoC last ended _ _(f_equal(@memory _ _)Exit)(YoC copied last _ _ Mem Lc))).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Same;destruct Same as(Next&EndArm).
assert(Ec:FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child))by(rewrite GcGl,FLOOKUP_UPDATE;exact Ev).
set(tab:=load_table(memory copied)child 168).
assert(Slot:Yan copied child 168 tab)by(split;[apply(Ycr copied child 168 Mc Fr);[lia|reflexivity]|apply Ybx]).
pose proof(proj1 Lc)as Field;change(tab=load_table(memory copied)msg 152)in Field.
assert(Msg:Yl copied msg 152=Word tab)by(rewrite Field;apply Ybx).
set(owns:=Yai base key stop).
destruct(YdaC copied last child tab key bs tx msg fence first owns key stop a b Mc Fr Key Ec Slot Msg Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rc(N.le_refl _)Al Hc Ah Hi ltac:(lia)Tail)as(warmed&fin&W&End&Back&Kw&Gw& (top&acc&Span&New) &Keep).
destruct(YdaD copied warmed bs tx msg fence first owns child Gc(or_introl Reg)Fr Keep Lc)as(Lw&Pc).
assert(Ea:Yo acc=Yo a)by(rewrite(proj1 New),Pc;exact(eq_sym(proj1 Rc))).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(Yhh9 input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child top acc b D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Order Floor Kw Al Gap New Lw Fr ltac:(now rewrite Ea)Fb Ord End)as(post&z&Stores&Done&Eq&Gz&t&Rz&Lz).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
assert(BasePost:Ydg post bs pl rows n bo arr tx log builder msg fence first)by(exact(YC8 post bs tx msg fence first owns base(fun b l O=>or_introl O)Gz)).
destruct(YdaB en post z child bs tx msg fence first base pl rows n bo arr log builder t acc b Me Ev0 Cells Fr Link Pub Reg BasePost Done(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ BasePost)Rz Lz)as(h&Res&Lres).
pose proof(Yd7a en post z child bs tx msg fence first base Me Ev0 Cells Fr Link Pub Reg BasePost Done)as BaseZ.
assert(Fz:Yj end_arm=Yj z)by(now rewrite Exit,Back,Eq).
assert(BaseArm:Ydg end_arm bs pl rows n bo arr tx log builder msg fence first)by(change(YaV(Yj end_arm)bs tx msg fence first base);now rewrite Fz).
destruct(Finish end_arm h acc(reached_trans _ _ _ _ _ _ Guard Next)EndArm BaseArm(Yi5 z end_arm _ _ _ _ Fz Res)(YoC z end_arm _ _(f_equal(@memory _ _)Fz)Lres))as(final&Rfin&Lfin).
exists final,acc;auto.
Qed.
  Theorem YhhD input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 112)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child 112=Yl gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd8U en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(YhhB input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd8V en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
  Theorem YhhE input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->List.In j[8;16;232] ->YgY en(child+n2w j)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:Y0W j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold Y0W;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZz en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(YhhB input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yda0 en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
  Theorem YhhF input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- right;apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
left.
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7R copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhh2 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd8P en post z child msg Me Ev Cells Link(reached_trans _ _ _ _ _ _ Site Stores)Done)as Disabled.
assert(ArmFlag:Yl end_arm msg 168=Word(n2w 1))by(change(Yl(Yj end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp&old&fresh&warm&Ptr&Alh&Hi&_&_&_&MF&FT&_).
unfold Yl;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
  Theorem YhhG input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs -> (raised=false ->YdH gate child msg) ->evaluate(Yf1,gate)=(YdZ raised rv,ended) ->Ydg ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd7X gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaV ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd7d start en u ended lower child bs tx msg fence first base rv M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End G).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7R copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhh2 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd7a en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YC8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
Qed.
  Theorem YhhH input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd44 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YJQ owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold YbE;right;right;right;right;right;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaV result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yj result)target=memory after target);now rewrite Hit].
change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd44 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yhh4 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yj result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(Yhgz input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(YpP z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read(N.le_trans _ _ _ Time(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalSite Where)))Target),(Wz target Obs).
change(memory(Yj m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yj ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdZj lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (YpP lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yj mark)target=memory ex target);now rewrite Entry.
Qed.
  Theorem YhhI input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaN,dispatch))) ->tracked st msg r ->YWq st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yj last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(Yech en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd46 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(Yecn en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yj before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yecl input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yj last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yj before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yj en)x=memory st x);now rewrite Entry.
Qed.
  Theorem YhhJ input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->tracked ex msg r ->YWq ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yj mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yecg mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Yd44 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(Yecn mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>YlO dispatch msg a \/YO1 start bs a).
assert(Obs:forall a,protected a ->YJQ owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YVH _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbE;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7k _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YWq after result r).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yj result)x=memory after x);now rewrite Hit]].
change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yj m)msg r);rewrite Fm;exact Ta).
pose proof(Yecg m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Yd44 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(Yecn m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(YhhI input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yhh3 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yj result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yj m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yece after result msg r Ta K5(proj1(Yecf _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YWq result lookup r).
{ apply(Yecm result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yece result lookup msg r Tr5 K6(proj1(Yecf _ _ _ _ _ _ _ Gr)));intros a C;unfold YD in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yecj lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yj ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yj mark)x=memory ex x);now rewrite Entry.
Qed.
Section SelectedAccessTableLt.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
  Theorem YhhK input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->tracked warmed msg r ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\ YaV post bs tx msg fence first owns/\YWq warmed post r/\Yl post msg selected=Yl warmed msg selected/\ (forall low,YaJ low(globals warmed) ->YaJ low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yecf warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YhhJ input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call Tr)as Ks;destruct(Yhh6 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(Ge&Wd&_);assert(Floor':forall low,YaJ low(globals ex) ->YaJ low(globals ef))by(intros low L;exact(Yie _ ex ef low val(proj1 Mw)Yed7 Yed8 YyN L Call))end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yl;apply Wd;left;unfold YD;rewrite YecW by lia;lia.
Qed.
  Theorem YhhL input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH gate child msg ->evaluate(Yf1,gate)=(YdZ false rv,ended) ->YaT gate h r ->Yl gate msg selected=Word(Yo r) ->(forall hp,Yn gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yaw r<=24) ->exists top r',YaT ended top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl ended msg selected=Word(Yo r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaT u top r' ->Yo r'=Yo r ->Yaw r'=Yaw r ->Yl u msg selected=Word(Yo r) ->(forall hp,Yn u hp ->w2n top<=w2n hp) ->exists top r',YaT ended top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl ended msg selected=Word(Yo r) /\forall hp,Yn ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply((Yecz selected selected_access)u top r' msg Tu);rewrite E1;exact Wu).
destruct((Yed4 selected selected_access)start en u ended lower child bs tx msg fence first base rv r' M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YI _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(Yfc u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yn in*;rewrite<-Hp;exact H. }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(reached_trans _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yecf gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YID _ _ _ _ Where)as Bc.
assert(Trc:YaT copied h r).
{ apply(Yfc gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yjz gate h r b len Trg Sg);unfold YD in C;lia. }
assert(Wc2:Yl copied msg selected=Word(Yo r)).
{ unfold Yl;rewrite Around;[exact Wg|left;rewrite YecW by lia;lia]. }
destruct((Yed6 selected selected_access)copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply((Yecz selected selected_access)warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(YhhK input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YI _ _ _ _ Done Mp)as Mz.
assert(Trp:YaT post top r1)by(apply(Yfc warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yl post msg selected=Word(Yo r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yn post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yn in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply((Yecz selected selected_access)post top r1 msg Trp);rewrite E1;exact Wp).
destruct((Yed3 selected selected_access)en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaT z top r1)by(apply(Yfc post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yl z msg selected=Word(Yo r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yn z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yn in*;rewrite<-Hr;exact Hh).
pose proof(Yd7a en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaV end_arm bs tx msg fence first base).
{ change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YC8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yj end_arm=Yj z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaT end_arm top r1).
{ apply(Yfc z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yl end_arm msg selected=Word(Yo r))by(change(Yl(Yj end_arm)msg selected=Word(Yo r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yn end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yn(Yj end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(reached_trans _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
  Theorem YhhM input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->YaT en h r ->Yl en msg selected=Word(Yo r) ->Yn en h ->(selected=152 ->Yaw r<=24) ->exists top r',YaT ended top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl ended msg selected=Word(Yo r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yj ex=Yj en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaT ex h r).
{ apply(Yfc en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply((Yecz selected selected_access)ex h r msg Trx);change(Yl(Yj ex)msg selected=Word(Yo r));rewrite SFx;exact W).
pose proof(YhhJ input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(Yhh7 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaT ef h r)by exact(Yfc ex ef h r Trx Dom Byte Ks).
assert(Hx:YaJ(w2n h)(globals ex)).
{ change(YaJ(w2n h)(globals(Yj ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yn in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(Yie _ ex ef(w2n h)val(proj1 Mx)Yed7 Yed8 YyN Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ destruct(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yj gate=Yj ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaT gate h r).
{ apply(Yfc ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yl gate msg selected=Word(Yo r)).
{ unfold Yl;rewrite Obs;[exact W|left;unfold YD;rewrite YecW by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yn gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yn(Yj gate)hq)in Hq;rewrite SFg in Hq;change(Yn ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yn in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(YhhL input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yj ended=Yj z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(Yfc z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yl(Yj ended)msg selected=Word(Yo r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yn(Yj ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTableLt.
  Theorem YhhN input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->(forall f,f=168 \/f=176 ->YgY en(child+n2w f)%w) ->forall floor a b,YfF en floor child a b ->Ybi en child msg ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->evaluate(YaN,en)=(YdZ raised rv,ended) ->exists gate z hp,reached YaN en Yf1 gate/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj ended=Yj z/\Ydg gate bs pl rows n bo arr tx log builder msg fence first/\YfF gate hp child a b/\Ybi gate child msg.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord low a b Rows Links LA LB Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ raised rv,last))in Eval.
destruct(YGW raised YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros cell Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhh7 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(R0:YfF ex low child a b)by(apply(Yi5 en ex);[now rewrite Frame,Eq|exact Rows]).
assert(L0:Ybi ex child msg)by(apply(YoC en ex);[change(memory(Yj ex)=memory en);rewrite Frame,Eq;reflexivity|exact Links]).
destruct(Yhh8 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)child low a b D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q R0 L0 Fr LA LB Ord Call)as(hp0&Re&Le).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6w _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
exists gate,z,hp0;split;[exact Site|split;[exact R|split;[now rewrite Final,Exit,Z|split;[exact Gg|]]]].
assert(Eg:Yj gate=Yj ef)by(now rewrite Gp,FramePost).
exact(conj(Yi5 ef gate _ _ _ _ Eg Re)(YoC ef gate _ _(f_equal(@memory _ _)Eg)Le)).
Qed.
  Theorem YhhO input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ raised rv,ended) ->Ydg ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ raised rv,last))in Eval.
destruct(YGW raised YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhh7 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6w _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YhhG input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(Ydg(Yj ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
  Theorem YhhP input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->List.In j[8;16;232] ->YgY en(child+n2w j)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhh7 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhhE input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
  Theorem YhhQ input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgY en(child+n2w 112)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Ya sys(strlit "target")operand ->Yl en msg 104=panSem.Word operand ->Yl ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhh7 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(YhhH input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhhF input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/memory(Yj ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yj gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yj ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yy)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
  Theorem YhhR input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaN,en))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgY en(child+n2w 112)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended child 112=panSem.Word msg/\Yl ended msg 136=Yl en msg 136/\(Yl ended msg 168=panSem.Word(n2w 1) \/Yl ended msg 104=Yl en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhh7 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhhD input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Flag&Child).
destruct(YhhF input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)child 112=panSem.Word msg/\Yl(Yj ended)msg 136=Yl en msg 136/\(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/Yl(Yj ended)msg 104=Yl en msg 104));rewrite Final,Exit,Z;change(Yl z child 112=panSem.Word msg/\Yl z msg 136=Yl en msg 136/\(Yl z msg 168=panSem.Word(n2w 1) \/Yl z msg 104=Yl en msg 104)).
all:rewrite Child,Flag;split;[unfold Yl;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold Yl;apply Obs;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h&_o&_f&_w&_&_&Hi&_&_&_&Room&Top' &_).
unfold Yl;rewrite Same;[apply Obs;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End QcDA.
Module QcDB.
Import QDF Qby QaD QaH Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Import Parameters.
Import QG QQ QY QgW QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk QyW Qdg Qig Qbr Qm6 QBU Qch Qln Qba Qij Qbk Qa4.
Import extra.
Import option.
Import Qao Qay QbM Qap QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK QcU Qfu Q6g.
Import QcS.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QgW QaX Qad Qah QaT QaL QG Qaw QZ QU Qan Qag QbY Qa9 QBU QyW Qij Qa4 Qac.
Import Qcu.
Import Qao Qay Qb04 Qes Qait Qas QaiF.
Import Qae QFM Qaa QjU Qb2 Qbk QJy Qx5 QaD QiP Qy0.
Import Qln.
Import Qat Qhl QDS Qba Qig Qbr Qm6 Qch Qap Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH QfF.
Import Qof FrameIterationWork Qgk Qdg.
Import QUk QgM QbX Qr7 Qbe.
Import ffi.
Import QAw QeG Qao Qww Qa7 Qa2 Qa3 Qa4 QiB Qdx.
Import QHK QyN QZJ QaN5.
Import QcU Qfu QDF Qcu QFM Qln QjU Qb2 Qx5.
Import Q6g QcDA QbF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YhhS selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t1 ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->YaT s h r ->Yl s msg selected=Word(Yo r) ->Yn s h ->(selected=152 ->Yaw r<=24) ->evaluate(preparation,s)=(None,t1) ->Ydg t1 bs pl rows n bo arr tx log builder msg fence first/\ exists top r' hp,YaT t1 top r' /\Yo r'=Yo r/\Yaw r'=Yaw r/\ Yl t1 msg selected=Word(Yo r) /\Yn t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YI _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yn in Hs,H;rewrite Hs in H;injection H as<-.
destruct(Yaz YA preparation s)as(j&Wk).
destruct(YDx s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd3d s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);first[exact Al|lia|exact Dom1|exact Byte1|unfold Yn;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(Yfc s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yl;rewrite Mem;exact W|split;[unfold Yn;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(YeaN s)as PrepR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YID _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Prep)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaN,dispatch))))by(pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Prep Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:YgY dispatch(child+n2w 168)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaT dispatch h r).
{ apply(Yfc s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YID _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yl dispatch msg selected=Word(Yo r))by(unfold Yl;rewrite SFd;exact W).
assert(Hd:Yn dispatch h)by(unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(YhhM selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)as(top&r' &Tre&E1&E2&We&He).
pose proof(YhhO input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YID _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(YI _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd3d ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yn;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(Yfc ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yl;rewrite MemT,MF;exact We|]]].
assert(Ht:Yn t1 he)by(unfold Yn in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.
Theorem YhhT input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first hp0 account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->YfF s hp0 child account storage ->Ybi s child msg ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->evaluate(preparation,s)=(None,t) -> (Yhs s child ->Yhs t child) /\exists hp acc,YfF t hp child acc storage/\Ybi t child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Rows Links LA LB Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yaz YA preparation s)as(work&Wk).
destruct(YDx s t work(proj1 M)Run Wk)as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem;split;[exact(Yd9E s t child Same)|exists hp0,account].
exact(conj(child_rows_data s t hp0 child account storage Mem Dt Bt Rows)(YoC s t child msg Mem Links)). }
pose proof(YeaN s)as Prep.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaN,dispatch))))by(pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w).
{ intros f Choice;apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:YfF depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))Rows)).
pose proof(YoC s depth _ _ Mem Links)as Ld.
destruct(YhhN input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord hp0 account storage(Yi5 depth dispatch _ _ _ _ Frame Rd)(YoC depth dispatch _ _(f_equal(@memory _ _)Frame)Ld)LA LB Eval)as(gate&z&hp1&Gate&Body&Same&G&Pair&WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ dispatch _ _(proj1 Me)dispatch_keeps_ev Gate));exact Edispatch).
pose proof(reached_trans _ _ _ _ _ _ Child From)as Active.
destruct(YhhC input ctxt s0 k sys dispatch gate z false val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P TimeLoc Edispatch Cells(proj2 LinkE)Egate Rec G Order Floor Pair WarmLinks LA LB Ord Body)as(top&acc&Rz&Lz).
assert(Fz:Yj finish=Yj z)by(now rewrite End,Same).
assert(MemZ:memory t=memory z).
{ rewrite(f_equal fst EndPrep:memory t=memory finish);exact(f_equal(@memory _ _)Fz). }
pose proof(path_mapped _ _ _ _ Me Gate)as Mg;pose proof(YI _ _ _ _ Body Mg)as Mz.
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dt,(proj2 M),(proj2 Mz);reflexivity).
assert(ByteZ:be t=be z).
{ rewrite Bt,(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
symmetry;exact(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ From Gate)). }
split.
{ intros Stack;apply(Yd9E finish t child EndPrep).
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgY dispatch(child+n2w j)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YhhP input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:YeK(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(Yda3 depth finish rv _(proj1 Md)O PrepRun)as(f&p&FpEnd&Sz&Both).
pose proof(YbU _ _(@Yoh _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists top,acc;exact(conj(child_rows_data z t top child acc storage MemZ DomZ ByteZ Rz) (YoC z t child msg MemZ Lz)).
Qed.
Theorem YhhU input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->evaluate(preparation,s)=(None,t) ->Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\ (Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24) /\ forall operand,Ya sys(strlit "target")operand ->Yl s msg 104=Word operand ->Yl t msg 168=Word(n2w 1) \/memory t operand=memory s operand.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yaz YA preparation s)as(work&Wk).
destruct(YDx s t work(proj1 M)Run Wk)as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem.
destruct Inputs as(ptr&_&_&To&_&Code&Flag&_).
unfold Yl in*;rewrite Mem;split;[exact Link|split;[exact Flag|split;[right;congruence|auto]]]. }
pose proof(YeaN s)as Prep.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaN,dispatch))))by(pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w).
{ intros f Choice;apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
assert(O:YgY dispatch(child+n2w 112)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
destruct(YhhR input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Transfer&Code).
assert(MEnd:memory t=memory finish)by exact(f_equal fst EndPrep).
assert(EndMem:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
assert(DispatchMem:memory dispatch=memory depth)by exact(f_equal(@memory _ _)Frame).
pose proof InputsE as(ptr&_&_&To&_&CodeAddr&Flag&_).
unfold Yl in*;rewrite MEnd,EndMem.
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|split]].
- destruct Code as[Off|Unchanged];[now left|right;rewrite<-Mem,<-DispatchMem;congruence].
- intros operand BoundTarget Operand.
assert(Oe:Yl dispatch msg 104=Word operand)by(unfold Yl;now rewrite DispatchMem,Mem).
destruct(YhhQ input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval BoundTarget Oe)as[Off|Held].
+now left.
+right;now rewrite Held,DispatchMem,Mem.
Qed.
End QcDB.
Module QcDC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QaH Qag Qj1 Qai QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qae Qad QU Q9x QbB QqE QaX Qa5 Qkf Qvl Qg6 Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY QbB Qzr Qxu QIT Qmv Qb3 Qb5 Qb3m QER QZ6 QfO Qht QaD QhN Qas Qby Qbk Qbb QaT.
Definition YhhV {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet).
Theorem YhhW {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YQi start sc bo arr pl rows n bs c protected ->reached YcT sc YhO e ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->YhhV o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Yqk sc msg).
{ apply(Ybed start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YNg start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y38 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YV7 e mid r C Pre)as(_& ->).
pose proof(YedU _ _ _ Tail)as ->.
destruct(YN5 e mid Yd9 top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YCm k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid Yd9 top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(YenC sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|exact Own]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Example YeEe:forallb(fun k=>forallb(entry_ok k Yd2F)(functions guestAst) &&keeps_key k Yd2F Yf3) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QcDC.
Module QcDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ3 QbIi QyN Qcq QbJ6 QQs Qae Qad QnC QG QJ SiteTracker Qe0 QU QF4 Qb1Z QQ QT Qac Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QaA QhD QRz Qawx Qag QbIj QaEj QbIg QaQ.
Lemma YhhX {F}(s t:state 64 F)tab body ls rt rv:mapped s ->Yn s tab ->w2n tab+88<=w2n Yy ->QJ.entry_call s(strlit "htab_new")Yfgw body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->Yfgz s t/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Enter Run;destruct(Yfgx s body ls rt(proj1 M)Enter)as(-> &K&C).
set(e:=set_locals ls(dec_clock s))in*;split.
- intros k I;pose proof(proj1(forallb_forall _ _)YeGd k I)as Q.
apply andb_true_iff in Q as[A B];exact(Yao k _ A(_,e)(proj1 M)B _ _ Run).
- intros a[Lo|Hi];[exact(Ybo2 e t tab rv M H ltac:(lia)Run a Lo)|].
assert(After:w2n tab+88<=w2n a)by lia.
exact(Yfgs e t tab _ _ rv(Yjx a(memory s a)) (proj1 M)H ltac:(lia)K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n tab+88<=w2n y)After Eq))eq_refl).
Qed.
Lemma YhhY {F}(s t:state 64 F)tab:mapped s ->Yfh1 s tab ->Ya s(strlit "written")tab -> (forall v,eval s YfiA=Some v ->exists ptr,v=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab) ->evaluate(YfiB,s)=(None,t) ->Yfgz s t/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M State W Keys Opt;unfold YfiB in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(QaA.YbP _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfiA;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfiA)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr& -> &Lo&Hi).
destruct(Yfh3 s t tab ptr _ M W R Lo Hi State Opt)as(_&Names&_&_&Keep).
exact(conj Names Keep).
- rewrite evaluate_eqn in Opt;injection Opt as<-;split;[intros k I|intros a Bound];reflexivity.
Qed.
Theorem YhhZ input ctxt s0 k name q s body ls rt rv fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(DecCall name One(strlit "htab_new")Yfgw q)s ->QJ.entry_call s(strlit "htab_new")Yfgw body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->exists tab stop,rv=ValWord tab/\sourceBase<=w2n tab/\Yzs fin tab stop 20 24/\Yn s tab/\Yfgz s fin/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory fin a=memory s a.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W&I&B).
destruct(YdbN start s Yfht(DecCall name One(strlit "htab_new")Yfgw q)M(Yaa _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(tab&Ptr&Base&High&Align).
pose proof Enter as E0.
destruct(Yfgx _ _ _ _(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y6v(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align ltac:(vm_compute;reflexivity)K Cap Run)as(Id&stop&New).
pose proof New as(_&_&Width&_).
exists tab,stop;split;[exact Id|split;[exact Base|split;[exact New|split;[exact Ptr|]]]].
exact(YhhX s fin tab _ ls rt rv Ms Ptr ltac:(lia)E0 Run).
Qed.
End QcDD.
Module QcDE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIi Q4I QbJ4 QbIh QyN QbJ6 QQs Qbf Qae QnC QG QY QJ SiteTracker Qe0 QU QF4 QFr Qb1Z QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJA QKD QbJ9 Qbb Qbk QcDD QbJB QhD.
Theorem Yhha input ctxt s0 k en final:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en YkE final ->YfiK en ->exists written second,sourceBase<=w2n written/\w2n written+88<=w2n second/\Yjf final written second/\ Ya final(strlit "written")written/\Ya final(strlit "set_for")second/\ Yn en written/\YU7 en final written.
Proof.
intros D start Root R Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(YbH _ _ _ _(Y8 _ _ _ _ R))as Domain.
pose proof(reached_byte_order _ _ _ _(Y8 _ _ _ _ R))as Endian.
pose proof(lr0 YcL en)as P.
rewrite written_prefix_shape in R.
change(lreach YcL en(Dec(strlit "msg")One Yfhy(Dec(strlit "te")One(Yfhz 8)(Dec(strlit "benv")One(Yfhz 0) (DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad&_)|(v&V&P1&R1)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad&_)|(te&T&P2&R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(ben&Bn&P3&R3)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|(body0&ls0&rt0&rv&fin0&Enter0&Run0&_&P4&R4)];[discriminate Bad|].
destruct(YhhZ input ctxt s0 k _ _ _ _ _ _ _ _ D(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ P3))Enter0 Run0)as(tab&stop& -> &Base&New&Initial&Names0&Keep0).
match type of P4 with lreach _ _ _ ?g=>set(gate:=g)in*end.
assert(Written:Ya gate(strlit "written")tab)by apply Yrf.
clear P P1 P2 P3 R R1 R2 R3;rename P4 into P;rename R4 into R.
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(Bad&_)|[At|(z&Run1&P2&R2)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ At)as[(Bad&_)|(? & ? &L&_)];[discriminate Bad|inversion L]. }
destruct(Yfgu _ _ _ _ _ Mg Written New Run1)as(Gl1&Loc&Ptr&Owned&Keep1).
pose proof New as(_&Al&Size&_).
pose proof(Yfh2 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Bad|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb3 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfh1 cond tab).
{ apply(YfiD z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|[At|(u&Opt&P4&R4)]];[discriminate Bad| |].
{ unfold YfiB in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(Bad&_)|(w&_&_&In)];[discriminate Bad|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(Bad&_)|(? & ? &L&_)];try solve[inversion L|discriminate Bad]. }
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ P3))as Mc.
destruct(YfiL cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu&Su).
destruct(YhhY cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(NamesOpt&KeepOpt).
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(Bad&_)|(body&ls&rt&bound_value&fin&Enter&Run&_&P5&R5)];[discriminate Bad|].
destruct(YfiJ input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second&Id&Order&Pair&First&Second).
destruct(YhhZ input ctxt s0 k _ _ _ _ _ _ _ _ D Site Enter Run)as(second' &endp&Id' &_&_&Before&Names2&Keep2).
rewrite Id in Id';injection Id' as<-.
pose proof(Yfss YkE _ _ ltac:(intros;discriminate)R5)as ->.
exists tab,second;split;[exact Base|split;[exact Order|split;[exact Pair|split;[exact First|split;[exact Second|split;[exact Initial|]]]]]].
split.
- intros name I;change(FLOOKUP(globals fin)name=FLOOKUP(globals en)name).
rewrite(Names2 name I),(NamesOpt name I),Gl,Gl1;exact(Names0 name I).
- split;[exact Domain|split;[exact Endian|split]].
+pose proof Pair as(h&a&d&H&_);exists tab,h;split;[exact Initial|split;[exact H|]].
pose proof(Yv7 _ tab second h Pair H);lia.
+intros a Away;change(memory fin a=memory en a).
rewrite(Keep2 a ltac:(destruct Away;[left|right];lia)),(KeepOpt a Away),Mem.
rewrite(Keep1 a ltac:(destruct Away;[left|right];lia));exact(Keep0 a Away).
Qed.
Import QVk.
End QcDE.
Module QtO.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx QU.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab Qck QN QG Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU QbF QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qck Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QG QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk Qck.
Import QbF.
Import QT QN QU Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import QaF Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QT QN QJ QU Qab QHK QyN.
Import Q8y FrameIterationWork QeG QaF Qgp QaH Qap Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork QU QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QU QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT QN QU Qap Qa2 Qpy Qa7 QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QU QPP QG QQh Qow Quj QbX Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QN QU QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN Qum Qbc QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QaF QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qk2 Qdx QG QpI.
Import QSu ProtectedGlobal Qas.
Import Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN QU Qbc Qap QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN QU Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QNN QOo Qkz Qck Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaF QaH Qck QG QP5 QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qab QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC.
Import Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qa2.
Import Qbu.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qe0 Qjy Qvj Qqb Ql5 QwK QaF Qgp Qab.
Import Qbe SiteTracker.
Import QaM.
Import Qe0 Q0m.
Import QmZ QkO.
Import Qck.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX QaT QG QU QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QG QaM Qab QbF.
Import QaH Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5 QjF QBh Qj5.
Import QhI QfS Qa9.
Import Qa2 Qpy QMs.
Import QR6 Qvj.
Import Q8O.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS QbCr.
Import QgA.
Import Qby.
Import Qdc ProtectedGlobal.
Import QbY.
Import QbM.
Import Qt5.
Import SiteTracker.
Import QcK.
Import QiP.
Import Qhl.
Import Qap Qow QOD QaQ Qha Qef QhA Qkb QzZ.
Import FrameIterationWork.
Import QUk QgM Qr7 Qbe QaF QeG Qbc Qww Qa3 Qdx.
Import QHK QyN QZJ QaN5.
Import QbF.
Import QfF Qgk.
Import QaX QaT.
Import Qab Qat.
Import QKL QNI.
Import Qas.
Import QN QT QJ Qck QaH QU QiB QbX QaM QG Qb1H QcD7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition Yhhb(start:state 64 HostMemory.HostMemory)lower:=forall x y,reached QG.entry_call start Ycj x ->evaluate(start_call,x)=(None,y) ->lower<=clock y ->forall bs pl rows n bo arr tx log builder msg fence first,Ym3 bs pl rows n bo arr tx log builder msg fence first y ->forall head,reached QG.entry_call start driver head ->Yj head=Yj y ->lower<=clock head -> (forall s t,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Ym3 bs pl rows n bo arr tx log builder msg fence first t) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yar=Some(ValWord(w2w op)) ->List.In(N.to_nat(w2n op))YfIy ->~Yf6n s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->Ym3 bs pl rows n bo arr tx log builder msg fence first t).
      End QtO.
Module QcDF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai QgE QJ Qaf QG Qaj QQ QN QT QfF QbX Qae Qad QU Q9x QqE QaX Qa5 Qkf Qvl Qg6 Qd7 QY QbB Qzr Qxu QIT Qb5 QER QZ6 QaD Qas Qbk Qbb QaT Qg7 Qfu QcU Qks QgR Qat Qby Qbi QZ Qmv QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yhhc {F}(s:state 64 F)top(owns:word 64->N->Prop)msg old fresh warm:List.Forall2(YaU s msg)message_access_rows warm ->Yeq s top owns((old++fresh)++warm) ->YbO s msg 152 ->YbO s msg 160 ->exists a b,Yl s msg 152=Word(Yo a) /\Yl s msg 160=Word(Yo b) /\YaT s top a/\YaT s top b.
Proof.
intros W G L1 L2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
destruct(proj1(proj1 G a Ia))as(Ba&Wia&Wda&Ca).
destruct(proj1(proj1 G b Ib))as(Bb&Wib&Wdb&Cb).
assert(Ra:Ybl s top a)by exact(conj Ba(conj Wia(conj Wda(YL9 _ _ _ _ _ _ Ca)))).
assert(Rb:Ybl s top b)by exact(conj Bb(conj Wib(conj Wdb(YL9 _ _ _ _ _ _ Cb)))).
exists a,b;split;[exact Sa|split;[exact Sb|split]].
- exact(conj Ra(Yf6r s msg 152 top a L1 Sa Ra)).
- exact(conj Rb(Yf6r s msg 160 top b L2 Sb Rb)).
Qed.
  Lemma Yhhd {F}(s t:state 64 F)top r:YaT s top r ->memaddrs t=memaddrs s ->be t=be s -> (forall c:word 64,w2n c+8<=w2n top ->memory t c=memory s c) ->YaT t top r.
Proof.
intros T D B Keep;apply(Yfc s t top r T D B).
intros b len cell Seg(C1&C2);pose proof(Yjz s top r b len T Seg);apply Keep;lia.
Qed.
  Theorem Yhhe {F}(start sc e w o t p:state 64 F)msg lower bo arr pl rows n bs c protected child:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YQi start sc bo arr pl rows n bs c protected ->reached YcT sc YhO e ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->YbO sc msg 152 ->YbO sc msg 160 ->memaddrs t=memaddrs o ->be t=be o ->(forall a,w2n a<scratchStart ->memory t a=memory o a) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->YbO p msg 152/\YbO p msg 160.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro L152 L160 DomT ByteT MemT Ep;subst p.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&BsG&TsG&Bl0&Tr0&Wr&Gr&_).
assert(Reg:Yqk sc msg).
{ apply(Ybed start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YNg start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y38 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YV7 e mid r C Pre)as(_& ->).
pose proof(YedU _ _ _ Tail)as ->.
destruct(YN5 e mid Yd9 top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YCm k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid Yd9 top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
destruct(Yhhc sc top _ msg old fresh warm Wr Gr L152 L160)as(ra&rb&Sa&Sb&Ta&Tb).
assert(Low:forall c0:word 64,w2n c0+8<=w2n top ->memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))c0=memory sc c0).
{ intros c0 C0;change(memory t c0=memory sc c0);rewrite MemT by(change(w2n Yy)with 2952790016 in Cap;unfold scratchStart;lia).
exact(table_older_words _ _ _ _ Frame c0 C0). }
assert(Dp:memaddrs(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))=memaddrs sc)by(change(memaddrs t=memaddrs sc);rewrite DomT;exact(table_memory_domain _ _ _ _ Frame)).
assert(Bp:be(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))=be sc)by(change(be t=be sc);rewrite ByteT;exact(table_byte_order _ _ _ _ Frame)).
assert(Cell:forall off,off<=160 ->Yl(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg off=Yl sc msg off).
{ intros off Off;unfold Yl;apply Low;rewrite Yzc by(pose proof(w2n_lt top);lia);lia. }
split;[exists top,ra|exists top,rb];(split;[rewrite Cell by lia;assumption|]).
- exact(Yhhd sc _ top ra Ta Dp Bp Low).
- exact(Yhhd sc _ top rb Tb Dp Bp Low).
Qed.
Import QaH Qai QZ QgE QJ Qaf QG Qaj QQ QN QT QfF QbX Qae Qad QU Qgk.
Import QY Qbb Qbk QVk QyN SiteTracker.
Import Qxu Qd7 Qg6 Qa5 QaX QzZ QbKo Qap QaJ Qg7 Qas.
  Definition Yhhf {F}(start:state 64 F)lower:=forall sc msg,reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YbO sc msg 152/\YbO sc msg 160.
  End QcDF.
Module QcDG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q4o QaG Qab QZa QaEp Qv7 Qbf Qaj Qdb Qdg QsQ Qdx QbK QZJ Qch Qap Qea QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QN QT QdV Qc9 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb3v.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem Yhhg {F}(en:state 64 F)ev msg(P:state 64 F->Prop):mapped en ->YF en ev ->YH ev ->Yer ev ->Yl en ev 112=Word msg -> (forall s t,mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->P s ->P t) -> (forall site f args,YFB f=true ->YJ site f args ->YcR Ya4 en P site f args) ->Yez Ya4 en P Ya4.
Proof.
intros M Active Rec Cells Link Move Calls.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yx s=Yx u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s).
{ intros s(u&Mu&Pu&E&D&B);apply(Move u s Mu(f_equal snd E)D B);[intros a _ _;exact(f_equal(fun x=>fst x a)E)|exact Pu]. }
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:Yez Ya4 en Live Ya4).
{ refine(YdCJ Ya4 en Live _ Y21 _ YbRE _ M Ya4 direct_prepare_plan).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros p Checked s r z At Prior Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(YI _ _ _ _ Run Ms)as Mz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Pack z Mz);apply(Move s z Ms);try assumption.
all:try exact(Get s Prior).
all:unfold Y21 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+exact(f_equal snd(YdJ no_reads Yh3 p Pure s z r(proj1 Ms)Run)).
+apply YbRD in Stores;destruct Stores as[->|[->| ->]];pose proof(YNe _ _ _ _ _ Run Flow)as ->;exact(proj2(Ybr _ _ _ _ Run)).
+intros a _ _;exact(f_equal(fun x=>fst x a)(YdJ no_reads Yh3 p Pure s z r(proj1 Ms)Run)).
+intros a Diff Low;pose proof(proj2(Yaf _ _(proj1 active_writer_table)Ya4 en p s(proj1 M)depth_keeps_active At))as Current.
unfold YF in Active;rewrite Active in Current.
apply YbRD in Stores;destruct Stores as[->|[->| ->]];pose proof(YNe _ _ _ _ _ Run Flow)as ->.
*exact(YtE s z _ _(ev+n2w 200)%w(w2n ev+192)Ms(YdQ s _ ev 200 Current)ltac:(rewrite YxH by(destruct Cells;lia);lia)Run a Low).
*exact(YtE s z _ _(ev+n2w 192)%w(w2n ev+192)Ms(YdQ s _ ev 192 Current)ltac:(rewrite YxH by(destruct Cells;lia);lia)Run a Low).
*assert(EnSlot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbpQ en s ev msg(proj1 M)Active EnSlot Link At)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);[lia|reflexivity]).
exact(proj2(proj2(YbT s z _ _ _ _(Ybj s _ msg(n2w 48)LocalMsg) (Yfl s ev 72 w Current Slot Read)Run))a Diff).
- intros p f args Checked Here s body ls rt r z At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(Pack z(YI _ _ _ _ Run(Ms:mapped(set_locals ls(dec_clock s))))).
apply orb_true_iff in Checked as[Helper|Reader].
+exact(Calls p f args Helper Here s body ls rt r z At(Get s Prior)Enter Run Flow).
+apply bool_decide_spec in Reader;subst f;destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)gas_used_decl Lookup)as ->.
pose proof(YdJ _ Yh3(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r(proj1 Ms)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Move s z Ms(f_equal snd Eq)Dom Byte(fun a _ _=>f_equal(fun x=>fst x a)Eq)(Get s Prior)). }
intros s r t At Prior Run Flow;apply Get;exact(Plan s r t At(Pack s(path_mapped _ _ _ _ M At)Prior)Run Flow).
Qed.
End QcDG.
Module QcDH.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx.
Import Qng Qaa SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK Qaa QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QN Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae Qad.
Import Qaa Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN Qot.
Import Q17 Qgk Q0u QcK QT QN QJ Qaa Qab QHK QyN.
Import Q8y FrameIterationWork QeG Qgp QaH Qap Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork Qaa Qbv QeG Qa2 QaP QaH.
Import panSem.
Import Qbv Qbu Qap Qaa Qa2 Qab.
Import lemmas.
Import QT QN QaZ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import Qaa QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT QN Qap Qa2 Qpy Qa7 QaZ Qbv Qaa QJ Qae.
Import Qb2 ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QPP QQh Qow Quj QbX Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ Qad QN QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qum QbM.
Import Qee QR7.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import QaZ Qcs Qjc QcG Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN Qbc QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 Qb2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaH QE1 Qbv QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe Qap Qa7 Qaa QN QT QnC QaZ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK Qbv.
Import QBh Qbu QmD QQi.
Import QaZ Qvj Qbp QbF.
Import Qb2 Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae Qad QaT Qaa QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import Qb2.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QaM Qab QbF.
Import QaH Qae Qdc Qlc QV0 Qby Qad Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qaa Qap Qbv Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN Qot.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5.
Import QjF QBh Qj5.
Import QhI QfS.
Import Qpy QMs.
Import QR6 Qvj.
Import Q8O.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import Qdc QbY.
Import QbM.
Import Qt5.
Import QiP.
Import Qhl.
Import Qow QOD Qha Qef Qkb.
Import FrameIterationWork.
Import QUk QgM QaZ Qr7 Qbe QeG Qbc Qww Qa3.
Import QHK.
Import QKL QNI.
Import QiB Qb1H QcD7.
Import QVk QaX.
Import Qad7.
Import QaN5 Q0u QzZ.
Import Qb2 Qbv Qa2.
Import QAi QQt QRa QcG QbKo QkY Qas Qgk Qby QaM QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ.
Import Qdx QcK.
Import QpI SiteTracker.
Import Qat Qa9 Qae Qaa QaT QJ Qad QT QN QdO Qab QaQ QyN QbX Qap Qmv QXd QbJ6 QbF Q7E.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher Yg9.
  Lemma Yhhh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev(w ht:word 64):Yv3 s bs pl rows n bo arr tx log builder msg fence first ev ->YU7 s t w ->Yn s w ->Yn t ht ->aligned 3 ht=true ->w2n ht<=w2n Yy ->YH ev ->Yv3 t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros(G& (C1&C2) &L1&L2)(Names&Dom&Byte& (hs&top&Hs&Ht0&Le) &Keep)Hw Ht Al Lim Fr.
pose proof G as(hp&old&fresh&warm&H&Ah&Hi&_&_&_&Msg&Top&_).
assert(E1:hp=w)by(unfold Yn in H,Hw;rewrite H in Hw;injection Hw as ->;reflexivity);subst hp.
assert(E2:hs=w)by(unfold Yn in Hs,Hw;rewrite Hs in Hw;injection Hw as ->;reflexivity);subst hs.
assert(E3:top=ht)by(unfold Yn in Ht0,Ht;rewrite Ht0 in Ht;injection Ht as ->;reflexivity);subst top.
pose proof(proj1 Fr)as Low;change(w2n Yy<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Up;change(w2n ev+280<=2965299200)in Up.
assert(Kl:forall a,w2n a+8<=w2n w ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a A _;apply Keep;left;exact A).
assert(Hc:forall off,off<=176 ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off O;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hm:forall off,off<=160 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off O;apply Keep;left;rewrite Yq by(pose proof(w2n_lt w);lia);lia. }
split;[apply(YfpS s t bs pl rows n bo arr tx log builder msg fence first w ht G H Ht Al(conj Le Lim)); [apply Names;cbn;auto|apply Names;cbn;auto|exact Dom|exact Byte|exact Kl]|].
split;[unfold Ybi,load_table in*;split;[rewrite(Hc 168),(Hm 152)by lia;exact C1|rewrite(Hc 176),(Hm 160)by lia;exact C2]|].
exact(YfpT s t bs pl rows n bo arr tx log builder msg fence first w G H L1 L2 Dom Byte Kl).
Qed.
      End QcDH.
Module QcDI.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QN Qbc QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QT QN QJ Qab QHK QyN.
Import Q8y FrameIterationWork QeG Qgp QaH Qap Qbc.
Import Relations.
Import Qbp Qa3 FrameIterationWork QeG Qa2 QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QN QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT QN Qap Qa2 Qpy Qa7 QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ QPP QQh Qow Quj QbX Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QN QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qum QbM.
Import Qee QR7.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import Qcs Qjc QcG Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN Qbc QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw Qbc.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaH QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QaX QaT QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QaM Qab QbF.
Import QaH Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5.
Import QjF QBh Qj5.
Import QhI QfS.
Import Qpy QMs.
Import QR6 Qvj.
Import Q8O.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import Qdc QbY.
Import QbM.
Import Qt5.
Import QiP.
Import Qhl.
Import Qow QOD Qha Qef Qkb.
Import FrameIterationWork.
Import QUk QgM Qr7 Qbe QeG Qbc Qww Qa3.
Import QHK.
Import QKL QNI.
Import QiB Qb1H QcD7.
Import QVk QaX.
Import Qad7.
Import QaN5 Q0u QzZ.
Import Qa2.
Import QAi QQt QRa QcG QbKo QkY Qas Qgk Qby QaM QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ.
Import Qdx QcK.
Import QpI SiteTracker.
Import Qat Qa9 QaT QJ QT QN QdO Qab QaQ QfO QyN QbX Qap Qmv QXd QbF QEs.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher Yg9.
  Definition Yhhi {F}(s:state 64 F)msg:=forall bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->Ytl s msg bs.
      End QcDI.
Module QcDJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ QT QcK QyN.
Import QpI SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QsI Qe0 SiteTracker QJ.
Import QaM QpI Qmv QT Qab.
Import SourceSemantics Parameters.
Import Qlc QcK QbJa.
Open Scope N_scope.
Definition YLN(f:funname):bool:=Yfjl f&&negb(bool_decide(f=strlit "warm_address")).
  End QcDJ.
Module QcDK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import SourceSemantics Parameters.
Import QKD QfO QtS Qht Qmv Qae Qad.
Import QpI SiteTracker QVk.
Import QbLJ Qbe Qas Qap.
  Section jointloop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR child:word 64).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg.
Definition authorization_invariant u:=layout u/\scan u/\Yjf u written second/\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Hypothesis child_record:YH child.
Lemma authorization_same_data s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout&Gr&Pair&Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0&a0&b0&Ptr&Al&Max&_).
assert(Top:Yn t h0)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yz2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp&a&b&H&A&Cap&_);assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
exact(Ywj s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.
  End jointloop.
End QcDK.
Module QcDL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsI Qe0 SiteTracker QJ.
Import QaM Qaq QpI Qmv QT Qab.
Import SourceSemantics Parameters.
Import QbG Q9s QbK6 QcT QaW QcK QG.
Import Base Classical.
Import words.
Import Qdx QG QJ Qf5 QT QcK QyN.
Import QpI SiteTracker.
Import Q9s Qat Qaq.
Import asm.
Import Parameters.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ Qap Qaq QT QJ.
Import QUo Qat.
Import SourceSemantics.
Import Qab QbK7 QbLs QhD Q9s QbK6.
Open Scope N_scope.
Example capture_selector_quote:Yfm YmL Yfqe Yng=true.
Proof. vm_compute;reflexivity. Qed.
Example capture_warm_parents:collect_sites(YjT Yflb)Yng=[Seq YTm Y9B] /\ collect_sites(YjT Yflc)Yng=[YflI] /\ collect_sites(YjT warm_test)Yng=[Yng].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yhhj {F}(s u:state 64 F)site xs:lreach Yng s site u ->YJ site(strlit "warm_address")xs ->exists ls body rt rv z,QJ.entry_call s(strlit "recover_authority")[Yt4]body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ u=set_var(strlit "rec")rv(set_locals(locals s)z) /\ xs=[Var Local(strlit "rec")] /\rv<>ValWord(n2w 0).
Proof.
intros Path Here.
assert(Mark:Yflb site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct capture_warm_parents as(P1&P2&P3).
destruct(ProofBatch0087.QbK6.Yfla Yflb Yng s site u _ eq_refl P1 Path Mark)as(mid&Path2&Edge).
destruct(seq_child_cases _ _ _ _ _(Ys6 _ _ _ _ Edge))as[(-> & ->)|(-> &_)]; [|discriminate Mark].
destruct Here as[_ ->].
destruct(ProofBatch0087.QbK6.Yfla Yflc Yng s _ mid _ eq_refl P2 Path2 eq_refl)as(test&Path3&Guard).
destruct(ProofBatch0087.QbK6.Yfla warm_test Yng s _ test _ eq_refl P3 Path3 eq_refl)as(before&Prefix&Bind).
pose proof(Yfss Yng s before ltac:(intros g b0 Eq;rewrite(proj1(proj2(proj2 selection_ast)))in Eq;discriminate Eq)Prefix)as ->.
pose proof selection_ast as(_&_&Capture&Test&_).
rewrite Capture in Bind;inversion Bind;subst.
rewrite Test in Guard;inversion Guard;subst.
match goal with Eq:(if negb _ then _ else _)=_|- _=>destruct(negb _)eqn:Nz in Eq;[|discriminate Eq]end.
do 5 eexists;repeat first[eassumption|split|reflexivity].
intro Zero;subst.
set(mid:=set_var(strlit "rec")(ValWord(n2w 0))(set_locals(locals s)u))in H6.
assert(Z:FLOOKUP(locals mid)(strlit "rec")=Some(ValWord(n2w 0)))by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(eval mid(Cmp asm.NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)))=Some(ValWord w))in H6.
cbn[eval]in H6;rewrite Z in H6;injection H6 as<-;discriminate Nz.
Qed.
End QcDL.
Module QcDM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsI Qe0 SiteTracker QJ.
Import QaM QpI Qmv QT Qab.
Import SourceSemantics Parameters.
Import QcK.
Import Base Classical.
Import words.
Import Qdx QJ QT QcK QyN.
Import QpI SiteTracker.
Import Qat.
Import asm.
Import Parameters.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ Qap QT QJ.
Import QUo Qat.
Import SourceSemantics.
Import Qab QhD QyN Qlc QcK.
Import Qmv.
Import QpI SiteTracker QVk.
Import Qbe Qas Qap.
Import QbLs.
Open Scope N_scope.
Lemma Yhhk f:Yfqe f=true ->f=strlit "recover_authority" \/f=strlit "warm_address" \/f=strlit "validate_authorization_checks".
Proof.
intros S;unfold Yfqe in S;cbn[map existsb]in S;repeat rewrite Bool.orb_true_iff in S;repeat rewrite bool_decide_spec in S.
destruct S as[E|[E|[E|E]]];[left;exact E|right;left;exact E|right;right;exact E|discriminate E].
Qed.
  End QcDM.
Module QcDN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QaH Qag Qj1 Qai Qof QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qae Qad Qah QU Q9x QqE QaX Qa5 Qkf Qvl Qg6 Qd7 QY QbB Qzr Qxu QIT Qmv Qb3 Qb5 Qb3m QER QZ6 QfO Qht QaD QhN Qas Qby Qbk Qbb QaT QcDC.
  Definition Yhhl {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor.
Theorem Yhhm {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YQi start sc bo arr pl rows n bs c protected ->reached YcT sc YhO e ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 ->Yhhl o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Yqk sc msg).
{ apply(Ybed start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YNg start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y38 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YV7 e mid r C Pre)as(_& ->).
pose proof(YedU _ _ _ Tail)as ->.
destruct(YN5 e mid Yd9 top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YCm k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid Yd9 top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(YenC sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact ArrF]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Import QtS QbIj.
  Theorem Yhhn input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->Yhhl o msg ->Yhhl(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&_&_&_&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yao _ _ opening_heap_table(Yf3,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:Yfgz o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeEe key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yao key _ C(Yf3,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YIH o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns;auto 10.
Qed.
End QcDN.
Module Q2K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QaH Qai QZ QgE QJ QG Qaj QQ QT QfF QbX Qah QU Qgk.
Import QVk QyN SiteTracker.
Import QzZ Qbv QbKo Qm6 Qap Q59 QkM QaJ Qb2 Qjj Qg7 QmL Qaw QaX Qa5 Qg6 Qd7 QaI Qxu QIT Qmv Qas Qby QaT QcDN Qr2.
  Definition Yhho {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YQi start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128.
Lemma Yhhp {F}(start:state 64 F)lower:Yhho start lower ->Yg49 start lower.
Proof.
intros W sc R L;destruct(W sc R L)as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat.
Qed.
Theorem Yhhq input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhho start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcT sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx w=Yx o ->reached YcT sc YhO e ->reached(Ysd(strlit "process_message"))w YaA p ->lower+1<=clock p ->Yhhl p msg/\ (exists bs pl rows n bo arr tx log buf fence first,Yak p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ YH child/\YdH t child msg/\Ybi p child msg/\YTv t child 168 264/\YTv t child 176 272.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yas _ _ _ _ WP);pose proof(YPO _ _ _ _ _ Route);pose proof(Yas _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(Warm sc Rc Early)as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA).
pose proof(Yhhm start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yaa _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA)as Scan.
pose proof(Yhhn input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
destruct(Y3K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Fr&_).
assert(Open:YdH t child msg/\load_table(memory t)child 176=load_table(memory t)msg 160/\YTv t child 168 264/\YTv t child 176 272).
{ destruct Scan as(base&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_).
pose proof(proj1 S)as(h&os&fs&ws0&Ptr&A&Cap&_&_&_&Bound&End&_).
pose proof(Yfnl o base tx msg fence first owns(proj1 S))as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Slot&Fit).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Cell&Bounds);unfold load_table;unfold Yl in Cell;rewrite Cell;change(w2n q+32<=scratchStart);lia. }
assert(Sized:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
exact(YdDd input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg tab Sized Name Slot Tabs). }
destruct Open as(Hd&L176&S168&S176).
assert(Mem:memory p=memory t)by(rewrite Ep;reflexivity).
split;[exact ScanP|split;[|split;[exact Fr|split;[exact Hd|split;[|exact(conj S168 S176)]]]]].
- destruct ScanP as(bs0&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_&_&_&Cover&_).
exists bs0,pl0,rows0,n0,bo0,arr0,tx,log,buf,fence,first.
exact(Yen p bs0 tx msg fence first owns _ Cover(proj1 S)).
- unfold Ybi;rewrite Mem;split;[|exact L176].
destruct Hd as(tab&_&C1&C2);unfold load_table;unfold Yl in C1,C2;rewrite C1,C2;reflexivity.
Qed.
Theorem Yhhr input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhho start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcT sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx w=Yx o ->reached YcT sc YhO e ->reached(Ysd(strlit "process_message"))w YaA p ->lower+1<=clock p ->YbO p msg 152 ->YbO p msg 160 ->Yhhl p msg/\YH child/\YdH t child msg/\ exists bs pl rows n bo arr tx log buf fence first,Ykw p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp L152 L160.
destruct(Yhhq input ctxt s0 k o ls rt t child msg p e sc w lower D U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp)as(Scan& (bs&pl&rows&n&bo&arr&tx&log&buf&fence&first&RM) &Fr&Hd&Links&_).
split;[exact Scan|split;[exact Fr|split;[exact Hd|]]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,fence,first.
exact(Yf6s p child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Fr Links L152 L160).
Qed.
End Q2K.
Module QcDO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaT Qat Qby Qmv QBz QaH Qai QgE QJ QG Qaj QQ QT QfF QbX Qah QU Qgk QaI QaG.
Import QVk QyN SiteTracker.
Import Qaw Qxu Qd7 Qg6 Qa5 QaX QzZ QbKo Qm6 Qap Qg7 Qof QmL Qas QcDC QcDF Q2K QcDN.
Import QZ.
Import ffi.
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qaj Qdx QaI QU.
Import Qng QaG SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QZ QT Qap Qai Qna QJ Qab QG Qil QiK QQ Qah QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbF Qai QJ QG QZ Qap QaG QjF QcK Qaj.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QaG QQ Qdx Qaj QG QJ QT QVF Qap QZ Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QmL.
Import QbF.
Import QT QU QaQ Qap QaG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QZ Qaj Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaw QaP Qah Qkz Qa3 QeG QaI QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qaw Qah QU QZ Qab QHK QyN Qai.
Import QaG Qaj Q8y FrameIterationWork QeG Qgp QaH Qap.
Import Relations.
Import Qbp Qai QaI Qa3 FrameIterationWork QU QaG QeG Qa2 QZ QaP QaH.
Import panSem.
Import Qbu Qap QZ Qa2 Qab.
Import lemmas.
Import QT QU QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QZ QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW QaG.
Import FrameIterationWork.
Import QAJ.
Import Qai QT QU QQ QZ Qap Qa2 Qpy Qa7 Qa5 Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import QmL Qab Qaj QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QT QJ QU QPP QG QQh Qow Quj QbX QZ Qap QCu Qaj QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QZ QaP Qf0.
Import Qa2 QgE Qgp.
Import ProtectedGlobal.
Import QaI Qlc QiZ QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qum QbM.
Import Qee QR7.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu QyS Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import Qcs Qjc QcG Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QU QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM Qd7 QhA Qah QaI Qef Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX Qa5 QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz QgE Qa2 Qg6 Qxu QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qai Qbp Qd7 Qow QaX QaI QaG QgV QIY.
Import Q4G.
Import QAw.
Import FrameIterationWork QeG QgE.
Import Qww.
Import ProtectedGlobal.
Import Qaj QaH QG Qah QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qaw QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap QZ Qa7 QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF QaG.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA Qg6 Qd7 QbX Qbe Qhl.
Import Qas.
Import Qai.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX Qa5 Qah QaT QG Qaw QZ QU Qaj QhI QaI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qai Qha QgV Qkb QiP QaT.
Import QG QaM Qab QbF.
Import QaH Qaj QaI Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import Qaw Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU QZ Qap QQ Qa7 QaG Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5 QjF QBh Qj5.
Import QhI QfS Qa9.
Import Qa2 Qpy QMs.
Import QR6 Qvj.
Import Q8O.
Import QgV QiZ.
Import QAR QaCv Qg2 Qai.
Import Qaci QKr.
Import ReachReturning Q1c.
Import Qa7.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV QmL Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import Qby.
Import Qdc ProtectedGlobal.
Import QbY.
Import QbM.
Import Qt5.
Import SiteTracker.
Import QiP.
Import Qhl.
Import Qow QOD QaQ Qha Qef QhA Qkb QzZ.
Import FrameIterationWork.
Import QUk QgM Qr7 Qbe QeG Qww Qa3.
Import QHK QyN QaN5.
Import QbF.
Import Qg6.
Import Qm6.
Import QBz.
Import QaX Qah QaT Qaw.
Import Qat.
Import Qof QfF Qgk.
Import QKL QNI.
Import Qas.
Import QaH QiB QgE QbX QaM Qa5 Qd7 Qb1H QcD7 QaI.
Import Qab Qaj Qdx QZJ QU QJ QQ QG QT QcK QkY QaG Qg7 Qap QZ QcDF Q2K QcDN.
Theorem Yhhs input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhho start(lower+1) ->Yhhf start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcT sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx w=Yx o ->reached YcT sc YhO e ->reached(Ysd(strlit "process_message"))w YaA p ->lower+1<=clock p ->Yhhl p msg/\YH child/\YdH t child msg/\ (exists bs pl rows n bo arr tx log buf fence first,Ykw p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child) /\ YbO p msg 152/\YbO p msg 160/\YF p child/\Yl p child 112=Word msg.
Proof.
intros D start U P Warm Links Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yas _ _ _ _ WP);pose proof(YPO _ _ _ _ _ Route);pose proof(Yas _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(Warm sc Rc Early)as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA).
destruct(Links sc msg Rc Early Mc)as(L152&L160).
pose proof(YhhW start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yaa _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro)as Scan.
assert(Sized:w2n msg+176<=scratchStart).
{ destruct Scan as(base&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_).
pose proof(proj1 S)as(h&os&fs&ws0&Ptr&A&Cap&_&_&_&Bound&End&_).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg Name Sized)as(K112&MemT).
destruct(Y3K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
destruct(Yhhe start sc e w o t p msg(lower+1)bo arr pl rows n bs c prot child M(Yaa _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro L152 L160 DomT ByteT MemT Ep)as(P152&P160).
destruct(Yhhr input ctxt s0 k o ls rt t child msg p e sc w lower D U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp P152 P160)as(S1&S2&S3&S4).
split;[exact S1|split;[exact S2|split;[exact S3|split;[exact S4|split;[exact P152|split;[exact P160|split]]]]]].
- unfold YF;rewrite Ep;exact Ev.
- rewrite Ep;exact K112.
Qed.
Import Qad7.
Import QaN5 Q0u QaI QzZ QBz.
Import Qa2.
Import QAi QQt QRa Qaw QcG QbKo QkY Qas Qgk Qm6 Qby QaM QaH QfF Qah Qai ProtectedGlobal.
Import QhA QaG QS7 QZJ.
Import Qdx Qaj QcK.
Import QpI SiteTracker.
Import Qat Qa9 QaT QZ QQ QG QJ QU QT QdO Qab QaQ QyN QbX Qa5 Qap Qmv QbF.
  End QcDO.
Module QcDP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QRD Qat Qa9 Qau Qmv QU QaB Qad Qae QQs QZ QQ QJ QcU Qcq Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Q8c QcU Qat Qau Qr8 QaB Qjy QZ QU Qfu Qdq Qbm.
Import alignment.
Import Qcq Qaz.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ Qhy QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT Qde QZ QU Qdn Qaj QhI QaB QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 QcU QaJ Qae Qau Qap QcF QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA QzT Qkl Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA Qc7 QFD Qe2 QdO Qkv QEC QeO QHD Qkt Qau Qa0 Qbm QaT Qat QMa QaM Qhy QaX Qfq Qcq QeZ Qde Qdn QhI QbY Qfi Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QtV QkI QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QJv Qfq QiF Qnj Qha Qkb Qox QiP QmI Qok Qpi Qpj QoC Qek Qp4 Qkk QrA Qth QAp QzI Qnl Qy7 QHZ QIi QIj QIt QB2 QBy QA3.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QwX Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR QcF QBC QQ QaB.
Import QpN QiN QTA Qaj QaQ QeZ QaT Qde Qa0 Qy7 QjJ QCJ QRY Qat Qae Qwr.
Import Qau QaJ Qpl Qby QZ Qfu QcU Qap.
Import ffi.
Import QCB Qde Qb1K Qb1M Qb1Z Qdc QaM Qcq Qh5 Qmv Qkk Qfu QRD Qas QDG Qa0 Qdq QaT Qbm QpZ Qkv QJq Qe2.
Import Q8w QbLN QbLO QbLP Qawo QdO QEf QGd Q2U Qat Qpl Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QBC QaR QaJ QKz Qax3 Qek Q0I QbLQ QcU QpN QbLR QbLS QlO QbLU Q8c QcF QRV.
Import pan_commonProps.
Import Qaz Qe2 Qas Qkv Qat Qp9 Qfi QfS QWh QaQ Qcq QdO QZ QT QU QiN QQ Qab QJ QaJ Qau Qae Qad Qbm Qdq Qa0 Qa9 QaR QlO QCf Qpl.
Import QcF QaT QbLe QbLS QWs.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhht {F}(s t:state 64 F)child r hp a ret bs tx msg fence first(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")a ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first owns/\(forall b len a0,owns b len ->YD b len a0 ->memory t a0=memory s a0).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 RT Bo To Fo.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yo r).
{ pose proof(Yecr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaT e2 hp r)by exact(Yh6 s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yn e2 h ->Ybl e2 h target ->Yo target=Yo r ->YaT e2 h target/\YpU(Yo target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target)) (array_order(table_arrays_at target))(Yde(table_arrays_at target))(table_stride target)a(Yaw target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yn in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Yba e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(Yecq hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
assert(RT2:Y7 e2 bs tx msg fence first owns).
{ destruct(YBr s bs tx msg fence first hp owns RT H)as(o0&f0&w0&_&_&_&_&Fr0).
exact(Fr0 e2 hp H2 Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun a0 _=>eq_refl)). }
destruct(Yfpd e2 z bs tx msg fence first(Yo r)a vw v owns Bo To Fo Me2 RT2 S152 Strong Ht Hk Hv Body)as(Final&Frame&_).
pose proof Final as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YBr z bs tx msg fence first hz owns Final Hz)as(o1&f1&w1&_&_&_&_&Fr1).
split.
- apply(Fr1 t hz);[unfold Yn;rewrite Gt;exact Hz|exact Az|split;[lia|exact Lz]|rewrite Gt;reflexivity|rewrite Gt;reflexivity|exact(eq_trans Dmt(eq_sym Dz))|exact(eq_trans Bmt(eq_sym Bz))|intros a0 _;rewrite Mt;reflexivity].
- intros b len a0 O C;rewrite Mt;exact(Frame b len a0 O C).
Qed.
End QcDP.
Module QcDQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv QU Qae QZ QQ QJ QcU QaV Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcU Qat Qjy QZ QU.
Import alignment.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa9 QcU Qae Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby QZ QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QdO Qat Qa9 Qae QJ QZ Qab QQ QT QU QaQ.
Import QaR QcU QlO.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QdO Qae QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import Qat QaR QVk QcU.
Import QT QU QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Q7E QaV Qa9 Qap QbNN QbNM QaT QbNO QcDP.
Open Scope N_scope.
  Theorem Yhhu {F}(s t:state 64 F)(child:word 64)o(bs tx msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) -> (forall key r,Ya s(strlit "addr")key ->Yl s msg 152=Word(Yo r) ->(forall hp,Yn s hp ->YaT s hp r) ->aligned 3 key/\Yau(fun b len=>b=key/\len=24)r/\forall hp,Yn s hp ->w2n key+24<=w2n hp) ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->Yv3 s bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first owns.
Proof.
intros M Ev KeyP Run0 Fin PL RT Bo To Fo.
destruct(Yfuy s t o(proj1 M)Run0 Fin)as(ret&Eo).
pose proof Run0 as Run;rewrite Eo in Run.
destruct(Yfv1 s t child ret bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR M Ev Run PL)as(r&S152&Slot&Bytes&TrR).
destruct(Yfv2 s t ret M Run)as(key&Ha).
destruct(KeyP key r Ha S152 TrR)as(Aa&Ap&Ka).
pose proof RT as(hp&_&_&_&H&Al&Lim&_).
exact(proj1(Yhht s t child r hp key ret bs tx msg fence first owns M Ev Slot Ha(TrR hp H)H Al Lim Bytes Aa(Ka hp H)Ap Run S152 RT Bo To Fo)).
Qed.
End QcDQ.
Module QcDR.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah QbI Qaq QbP QiB Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QDH QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QhA QaMx Qer Qic.
  Theorem YVC input ctxt s0 k(en z:state 64 HostMemory.HostMemory)addr v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)en ->scratchStart<=w2n addr ->evaluate(Yh guestFn_acct_empty,en)=(Some(panSem.Return v),z) ->memory z addr=memory en addr.
Proof.
intros D start At Floor Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YJ(Yh guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YJ _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply YaoZ;exact Body]]. }
assert(G:YiN start(strlit "empty_trie_root"))by(change(YiN s0(strlit "empty_trie_root"));eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(Ybp1 start en _ _ b ls rt addr M(Yaa _ _ _ D)G At Site Entry Floor)as Foot.
pose proof(Yh0 _(set_locals ls(dec_clock en))addr C Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ C Entry)_ _ Make)as Keep.
change(memory(Yj z)addr=memory en addr);rewrite Close,(Ykz _ _ _ _ Tail);exact Keep.
Qed.
End QcDR.
Module QcDS.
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
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU Qad QT QN QpZ Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Import QBC QaJ QaD QLc Qb3 QJq QlO QqA Qe2 QKz Q0I QcH Q8w QfO Qb4U Qek QeX Qb4T QbLN QbLO QbLP.
Import words alignment.
Import Qawo QhP Qat Qa9 Qau Qmu QdO Q78 QEf QGd QQ QN QT QJ QU Qae Qad Q2U QaJ QcH.
Import Parameters.
Import Qat Qpl Qa9 Qau Qae QJ QZ Qad Qab QQ QN QT QU QaQ.
Import QBC QaJ QaD QLc Qb3 QKz Qax3 QcH Qek Q0I QqA QbLQ QbLR QbLS QlO Q5u QbLU Qlq QTp.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhhv {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YwK s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In spec tx_rows ->YenK s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yo row=dst/\YaB t hp row) /\ (forall h,Yn s h ->exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top<=w2n Yy) /\ YwK t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YenL s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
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
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaB s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcI key(Yaw item)x ->exists b len,Yop extended peers b len/\YD b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yaw item<=dimword 64)by congruence.
destruct(Yepi s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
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
split.
{ exists top,new;split;[exact P|split;[change(Yo item=dst);congruence|exact New]]. }
split.
{ intros h0 H0';unfold Yn in H0';rewrite H in H0';injection H0' as E0;subst h0;exists top;exact(conj P(conj Align Span)). }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
intros b0 l0 Piece;apply Cov;exact(YxF s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcDS.
Module QcDT.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qat Qa9 Qau Qmv QJ Q8O QT.
Import lemmas.
Import QT Qab QJ Qat Qau Qjy.
Import alignment.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb Qox QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 Qau QJ Qab QT QaQ.
Import QaR QTp QlO.
Import pan_commonProps.
Import Qas Qat QfS QaT QaQ QdO QT QiN Qab QJ Qau Qa9 QaR QlO QCf.
Import QTp.
Open Scope N_scope.
    Lemma Yhhw {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns owns' X:Y7 s bs tx msg fence first owns' ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns' X.
Proof. intros R(_&P);exact(conj R P). Qed.
Import Qau Qat Qa9.
  Lemma Yhhx r(base:word 64)(bytes:N):Yau(fun c k=>c=base/\k=bytes)r ->YoY base bytes(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yde(table_arrays_at r))(Qat.table_stride r).
Proof.
intros A;unfold YoY.
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))|].
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))|].
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|].
exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
Qed.
End QcDT.
Module QcDU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv QZ QJ Q8O QT.
Import lemmas.
Import QT Qab QJ Qat Qjy QZ.
Import alignment.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QZ QhI QbY Qab Qat QfS Qa9 Qbi QaD Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv Qas Qbi QaT.
Import QdO Qat Qa9 QJ QZ Qab QT QaQ.
Import QaD QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import QdO QaT QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import QVk QkY QZ QiF QT Qa7 QaZ Qap Qbe QgI Qab Qa9 Qat QYL Qhl QaD Qbi.
Open Scope N_scope.
  Lemma Yhhy {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->exists w,List.In w wl/\Yo w=Yo r.
Proof.
intros W off r Off S;unfold QaD.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yo a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yo a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
  End QcDU.
Module QcDV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qau Qmv Qae QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qat Qau Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 QaJ Qae Qbh Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby Qbh Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv QeR Qas QaT.
Import QdO Qat Qa9 Qbh Qau Qae QJ Qab QT QaQ.
Import QaR QaJ QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import QaJ QaR QeR.
Import SiteTracker ProtectedGlobal Qmv Qa9.
Import Q0l.
Import Qat QT Qa7 QmZ Qae Qbe Qr7 QaQ QJ Qab Qha QaT.
Import Qau Qas5.
Import Qatg QdO QCf Qbh QZM QbNJ.
Open Scope N_scope.
  Definition Yhhz(X:word 64->N->Prop)(hp kb:word 64)(b:word 64)(n:N):Prop:=band_region X 0 hp b n/\(w2n b+n<=w2n kb \/w2n kb+52<=w2n b).
  Import QbNJ Qbe QaJ QeR Qbh QZM QaR QT QJ Qae Qab QiP QhA QaX Qau Qa9 QaT Qat QVk.
    Lemma Yhi0 {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns kb 64 ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n tx ->Yn s hp ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(Yne s h hp Ptr H)as E;subst h.
unfold Yi1 in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcE s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
End QcDV.
Module QcDW.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv Qae QJ Q8O QT.
Import lemmas.
Import QT Qae Qab QJ Qat Qjy.
Import alignment.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qae Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 Qae QJ Qab QT QaQ.
Import QaR QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import QdO QaT QaQ.
Import SiteTracker ProtectedGlobal QJ.
Import Q0l.
Import QaR QkY Qae QiF QT Qa7 Qap Qbe QgI Qab Qa9 Qat QYL Qhl QVk Qmv.
Open Scope N_scope.
  Import QaR.
  Lemma Yhi1 {F}(s t:state 64 F)(bs tx msg f g f2 g2:word 64)(P Q:word 64->N->Prop):Y7 s bs tx msg f g P ->Y7 t bs tx msg f2 g2 Q -> (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) ->Y7 t bs tx msg f g Q.
Proof.
intros(h1&_&_&_&H1&_&_&_&F1&F2&F3&F4&_)(h2&o&fr&w&H2&A&C&B1&_&_&_&_&Gb&Gt&Bl&Tl&Wl&G&N&Bd)Mono.
pose proof(Mono h1 h2 H1 H2)as Le.
exists h2,o,fr,w;split;[exact H2|split;[exact A|split;[exact C|split;[exact B1|split;[exact F1|split;[exact F2|split;[exact F3|split;[lia|]]]]]]]].
exact(conj Gb(conj Gt(conj Bl(conj Tl(conj Wl(conj G(conj N Bd))))))).
Qed.
Import QT QiF Qef QJ Qnj Qha QgV Qae Qkb Qab QiP Qat QaQ Qa9 Qap.
Import Parameters.
      End QcDW.
Module QcDX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO QQ QN QJ Qae QbE QbO Qa0 QaT Qc2 Qat Qau Qaz Qas QZ Qab QU Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa9.
Import Qr5 Qbe QLG.
Import panLang.
Import QT QeO QcH.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q6A QXD Qb31 Qb3D Qb3C Qb3B QhP QsA Qa0.
Section CodeSender.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdP(YbE bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row:= (Build_record_table 40 52 56 8).
Lemma Yhi2(s t:state 64 F)tab key value ret:YcQ bs pl rows count bo arr tx log buf extra s ->Yl s tx 40=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+52<=dimword 64 -> (forall x,YcI key 52 x ->exists b len,extra b len/\YD b len x) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall x,Yelu bs pl rows count bo arr tx log buf extra s x ->memory t x=memory s x.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Slot M T K V Fit Covered Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yeq s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b&len&Own&Contained).
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ fresh row Tx Member)as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yl s tx 40=Word(Yo item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(Ycy7 s t hp combined(old++pre)item post key value ret Full Unique Range ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c&n&E&C);exists c,n;split;[left;right;exact E|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(_&_&_&_&_&_&Keep).
apply(Keep b len x);[|exact Contained].
destruct Own as[R|[E|(q&Q&Bytes&Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
rewrite Eq in Q;apply in_app_or in Q as[A|[Same|B]].
- apply in_or_app;left;apply in_or_app;right;exact A.
- subst q;change(Yaw item=52)in Size;lia.
- apply in_or_app;right;exact B.
Qed.
Local Abbreviation layout:=(YcQ bs pl rows count bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Yhi3(s t:state 64 F)sender:mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->query_owned extra sender ->YFn s tx sender ->YFn t tx sender.
Proof.
intros M Layout Own Bound Addr Run Q S.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yj en));rewrite Entry;exact Layout).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,extra b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YD;rewrite(YoW addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
refine(Yelr s t tx sender _ D E _ S).
- change(FLOOKUP(globals(Yj t))(strlit "ts")=FLOOKUP(globals(Yj s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(YqA en fin hp rv Me Pe A Limit Body));right;left;reflexivity.
- intros r ks ns overlay R O View x Cell.
change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry.
apply(Yhi2 en fin(Yo item)addr(n2w 1)rv Le Se Me T K V Fit Query Body x).
change(Yelu bs pl rows count bo arr tx log buf extra(Yj en)x);rewrite Entry.
apply(Yelw bs pl rows count bo arr tx log buf extra(Yj s)sender r ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell).
Qed.
End CodeSender.
End QcDX.
Module QcDY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qlc QiZ Qgk.
Import Parameters.
Import QT QJ Qaf QG QQ QDJ QCr Qad Qdc QdD Qeq.
Import alignment.
Import extra.
Import QcB Qan Qaa QiB QaQ QT QJ Qaf QG QQ QDJ QCr Qad Qdc QdD Qeq.
Import panSem.
Import Qad QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 Qaa QgM QaM Qar Qwt QG.
Import Qlc.
Import QJ Qaf ProtectedGlobal.
Import Qad Qan QcB QiB QDJ QaQ QaV.
Import list.
Import QT QJ Qaf QiB Qyy QG QQ Qbe QaQ Qad QbP QCr QAl QgV QZJ QaH Qar Qaa.
Import SourceSemantics.
Import Qar QaV.
Import QgV QT QJ QG QQ QaT Qad Qab Qaa QiP QhA QaX QZJ Qdx Qaf QaCs QiB QbX Qdc QaH Qyy.
Import Base.
Import QQ QG QJ Qaf QT Qar Qad Qan QDJ.
Import ffi.
Import QAw QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG QaV QiB Qdx Qap Qaa QbP.
Import SourceSemantics Parameters.
Import Qyy QHK QyN QZJ QhA QaMx QAl QaQ QhI QaM QCr.
Import words alignment.
Import QiB Qlc QbIk QbP QDJ QCr QaMx QaQ QZJ QarB Qaf QgV QJ QaV QG Qad QAl QT QQ QdH QoT Qa7 QmZ.
Import Qaa Qar QkO Qf0.
Import QbKn Qap Qaa.
Open Scope N_scope.
Lemma Yhi4:w2n Yy<=scratchStart.
Proof. apply N.leb_le;vm_compute;reflexivity. Qed.
  Theorem Yhi5 {F}(start en t:state 64 F)child buf out(low:N)(sp:word 64):mapped start ->base_addr start=n2w sourceBase ->(forall k,List.In k YBY ->YiN start k) ->reached QG.entry_call start YxB en ->YH child ->w2n buf+64<=w2n Yy ->w2n YG<=w2n Yy -> (forall p v,reached YxB en p v ->FLOOKUP(globals v)YRY=Some(ValWord buf)) ->YkB(YlB low)en -> (forall v,reached(Yh guestFn_ws_get_account_optional)en YMO v ->Yb5 v YcZ YcY YG) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child -> (forall v,reached YxB en Yw0 v ->YZ v) ->evaluate(YxB,en)=(out,t) ->Yah out ->forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory en(child+n2w j)%w.
Proof.
intros M B Roots Source(Lo&Hi&_)Lb Lf Nib Floor Lay Sp Cap Arenas Run Fin j Jj.
pose proof Yhi4 as HS.
assert(Off:w2n(child+n2w j)%w=w2n child+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;assert(SE:scratchEnd<=18446744073709551000)by(apply N.leb_le;vm_compute;reflexivity);destruct Jj as[->|[->| ->]];lia. }
pose proof(YN _ _(proj1 M)_ _ Source)as C.
apply(Yfng en t _ buf out low C);[lia|lia|lia|exact Nib|exact Floor|exact Lay| |exact Run|exact Fin].
apply(witness_decoder_high start en _ sp M B Roots Source Sp);[lia|lia|exact Arenas].
Qed.
End QcDY.
Module QcDZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ Qf5 QT QcK.
Import words alignment.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qap.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qf5 Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l Qat Qa9 QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB Qf5 QHK QyN QaMx Qdx QkY QZJ Qb12 QaQ Qab.
Import ProtectedGlobal.
Import Qap Q9K QcG Qas QhA QaT QJ QT QcK Qb4B.
Open Scope N_scope.
Definition Yhi6 f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "acct_empty")||bool_decide(f=strlit "ws_get_account_optional").
Example getter_tree_checked:Yfm YmL(Yep7 Yhi6 7)(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDZ.
Module QcDa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q9K QcG Q5u Qb4W Q0I Qek Qas QhA Qdt QzT QaT Qbm Qa0 QJ Qaf Qaq QU QN QT Qak QcK Qb41 QDI Qkl QcT Qav Qb4X QcDZ Qb4B Qdx Qf5.
Open Scope N_scope.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Yhi7(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account \/p=Yh guestFn_account_exists.
Lemma Yhi8 p:YYH p ->Yhi7 p.
Proof. intros[->|[->| ->]];[left|right;left|right;right;left];reflexivity. Qed.
Lemma Yhi9 {F}(root:prog 64)(en u:state 64 F)key actual:Yhi7 root ->code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents root en u setter C ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaR _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YeoW root en key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YeoH in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcOW in Args;cbn[YJ]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(YCt x f _ _ _(YN _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YX8]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem YhiA {F}(root:prog 64)(s u:state 64 F):Yhi7 root ->code s=Yi ->reached root s setter u ->exists field holder tab key,(field=QhA.Yt1 \/field=block_reads) /\ YF7 u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents root s u setter C ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaR _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:YcvM args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(YcvM args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YcvM in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcOU ?f ?xs=true|- _=>rewrite(YcOW f xs H)in Enter;destruct(YCt caller f setter ls rt(YN _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Example account_exists_tree_checked:Yfm YmL(Yep7 Yhi6 7)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDa.
Module QcDb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qap.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qf5 Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 QsI Qe0 QpI Qmv QcK Q0l Qat QaT Qa9 Q8O.
Import SiteTracker.
Import Qbe.
Import QgM Qwt.
Import QiZ Qgk.
Import QaCs QbX Qdc.
Import QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qab QaH.
Import Qf5 Qdx Qap QHK QyN.
Import QhA QhI QaM QiB QT Qlc QaMx QaQ QZJ QarB QgV QJ.
Import Qqb.
Import Qa7 Qbe QgI.
Import QYL Qhl QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP Qa9 Qat.
Import Q9K Qas QaT QaQ.
Import QkY QZJ Qb12.
Import Qap.
Import QhA.
Import Qdx Qab QJ Qf5 Qby QcG QT ProtectedGlobal QcK.
Import QcDZ Qb4B.
Open Scope N_scope.
  Example get_account_tree_checked:Yfm YmL(Yep7 Yhi6 7)(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDb.
Module QcDc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QJ Qgr QmN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork Qaj.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0.
Import lemmas.
Import Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import QbDC Qa3 Qbo QT QgI Qf0 QaM QQ Qr7 Qbe.
Import ProtectedGlobal.
Import QaQ.
Import alignment.
Import Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 Qqb QT QJ QG QQ QaT Qab QiP QhA QaX Qaj QbX Qbe.
Import extra.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qmv Q8O Qjy.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX QaT QG Qaj QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qbo Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA Qaj QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QQ QG QT QaQ.
Import QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import SiteTracker ProtectedGlobal.
Import Q0l.
Import QkY QgI.
Import QYL Qmv.
Import QiF Qef Qnj QgV Qkb QiP.
Import Qap.
Import Qas Qr5 Qb3D.
Import Qa7 QmZ Qr7 QaQ Qab Qha.
Import Qas5.
Import Qatg Qaj QdO QCf.
Import Qbe.
Import QVk Qhl.
Import Qa9 Qat QaT QQ QT QJ QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import Qaj.
Import QgM QaM Qwt QG.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import QEx.
Import QR7.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G.
Import QF7 Qa3C.
Import QPT.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import QdH QoT.
Import Qf0.
Import Q4G.
Import QAw QeG Qww.
Import QP5.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import Qg2 Qil QiK Qar5.
Import QiB QjF QBh Qj5 QhI QbY QfS Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa7 QbM QSF.
Import QbF Qbp QaT Qhl QR6 QAi QQt QRa QcG QbKo Qas Qgk Qby QaH QfF QhA QS7.
Import QVk QZJ QkY QcK Qb12 Qb3z Qbe QaM.
Import ProtectedGlobal.
Import QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qf5 Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc QG Qdx QpI Qaj Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk Qas QsI Qe0 QpI Qmv Q0l Qat QaT Qa9.
Import QHK.
Import QkY Qb4B QcK Qb12 Qbo QhA.
Import Qab.
Import Qap Qbe.
Import ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import QiZ Qgk.
Import Qf5 Qdx Qaj QaCs QbX Qdc QaH.
Import QhI QaM QiB QT Qlc QaMx QaQ QQ QZJ QarB QgV QJ QG.
Import Qap Q9K Qas QaT.
Import QhA.
Import Qdx Qaj Qab QJ Qbo Qf5 QQ QG Qby QcG QT ProtectedGlobal QcK.
Import Qb4B.
Open Scope N_scope.
  Lemma YhiB {F}(R:state 64 F->Prop)(RS:forall a b,mapped a ->Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:mapped s ->QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaX o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaX r ->R t.
Proof.
intros Ms At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
pose proof(YI _ _ _ _ B Ms)as Mu.
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-.
pose proof(YI _ _ _ _ Z Mu)as Mz.
match goal with|-R ?endp=>exact(RS z endp Mz eq_refl eq_refl eq_refl(Tail v u z o B AtT Z Flow))end.
- pose proof(YI _ _ _ _ B Ms)as Mu.
injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-R ?endp=>exact(RS u endp Mu eq_refl eq_refl eq_refl(Raised exn u B))end.
Qed.
Definition validate_tail:prog 64:=match Yh guestFn_validate_authorization_checks with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YhiC f:=bool_decide(f=strlit "get_code").
Example validate_shape:Yh guestFn_validate_authorization_checks=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail.
Proof. reflexivity. Qed.
Example validate_tail_checked:Yfm YmL(Yep7 YhiC 7)validate_tail=true.
Proof. vm_compute;reflexivity. Qed.
  End QcDc.
Module QcDd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qag Qdc Qa6 QQ Qaf QJ QG Qbz.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QVk Qmv QyN Qah Qaz Qcd Qdf SiteTracker Qdc QQ Qat Qas.
Open Scope N_scope.
  Lemma YhiD input ctxt s0 k st p u bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)).
Proof.
intros D start Visit Full Bs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base&BG&Key).
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Full));exact Key.
Qed.
End QcDd.
Module QcDe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qap.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q9s Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import QVk Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO.
Import QsI Qe0 SiteTracker.
Import QpI Q0l QaT Qat Qa9 Qmv Qb1Z QaM Qf0 QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx Qdx QkY QZJ Qb12 QhA QJ QaQ QT Qab.
Import ProtectedGlobal.
Import Qap Qlc QcK Q9s.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QT Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import Q1E QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0 Qqf QbD6 Qarr Qee.
Import SiteTracker.
Import QbDC Qa3 Qf0 QaM Qr7.
Import Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 QbX Qqb.
Import QkY Qa7 QgI.
Import QYL QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP Qap.
Import QdO Qas Qab QaQ Qr5 Qbe Qb3D.
Import Qhl.
Import Qa9 Qat QaT QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QT QnC Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qmv Qjy.
Import QEx.
Import QR7.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QPT.
Import QeG.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QjF QBh Qj5 QaX QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 QbM QSF.
Import QbF Qbp QaT Qat Qhl QR6 Qbe.
Import ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import QiZ Qgk.
Import Qdx QaCs QbX Qdc QaH.
Import QhI QaM QiB QT Qlc QaMx QaQ QZJ QarB QgV QJ.
Import Qap Q9K Qas QaT.
Import QhA.
Import Qdx Qab Qby QcG QT ProtectedGlobal QcK.
Import QtK QEr QEM QJ Q9s Qjy Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Open Scope N_scope.
Example rec_guard:YflF YflI=Cmp asm.NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)).
Proof. vm_compute;reflexivity. Qed.
  End QcDe.
Module QcDf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QJ Qf5 Qbf Qdb QT QaU Qbo QcK QyN QXd.
Import QpI SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QsI Qca Qe0 SiteTracker QJ.
Import QXd QaM QpI QbK1 Qmv QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import Qlc QcK QaU.
Import QbK1 Qca.
Open Scope N_scope.
Definition YhiE(q:prog 64):bool:=Yfl9 q||YmL q.
Example site_quote:Yfm YhiE(fun f=>arithmetic_reader 8 f)Yg9=true.
Proof. vm_compute;reflexivity. Qed.
Example site_filter:List.filter Yfl9(Qca.subs Yg9)=[Y4p].
Proof. vm_compute;reflexivity. Qed.
Lemma YhiF q:List.In q(Qca.subs Yg9) ->Yfl9 q=true ->q=Y4p.
Proof.
intros In0 B;assert(In1:List.In q(List.filter Yfl9(Qca.subs Yg9)))by(apply filter_In;auto).
rewrite site_filter in In1;destruct In1 as[<-|[]];reflexivity.
Qed.
  Theorem YhiG {F}(head last:state 64 F)r(P:state 64 F->Prop)lower:mapped head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall s o t,lreach Yg9 head Y4p s ->evaluate(Y4p,s)=(o,t) ->YaX o ->lower<=clock t ->P s ->P t) ->P head ->P last.
Proof.
intros M Run Flow Cut Same Site Old.
refine(YEx Yg9 head P _ _ M Same _ _ site_quote r last Old Run Flow).
- intros q Ok s o t Lex Live E Out;pose proof(Y8 _ _ _ _ Lex)as At;unfold YhiE in Ok;apply orb_true_iff in Ok as[Sel|Pure].
+pose proof(YhiF q(Qca.lreach_sub _ _ _ _ Lex)Sel)as ->.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Site s o t Lex E Out ltac:(lia)Live).
+pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)E)D B Live).
- intros q f xs Read Here u b ls rt o t Lex Live Enter E Out;pose proof(Y8 _ _ _ _ Lex)as At.
set(call:=set_locals ls(dec_clock u))in*;pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Fund:P call)by exact(Same u call Mu eq_refl eq_refl eq_refl Live).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same call t Mu(Yb3 8 f Read _ _ _ _ Look call t o(proj1 Mu)E)D B Fund).
Qed.
End QcDf.
Module QcDg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ QN QT QcK QyN QXd.
Import QpI SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU QsI QamF Qca Qe0 SiteTracker QJ.
Import QXd QaM QbK0 QpI QbK1 Qmv QT QN Qab.
Import SourceSemantics Parameters.
Import Qlc Qav QcK.
Import QbK1 Qca QJ QaM Qav QN QT QWx QgM QbJz.
Import alignment.
Import QaX.
Import alist.
Import extra.
Import option.
Import QN QT QU QaM QJ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX.
Import panSem.
Import SiteTracker.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 Qqf Qbe Qq3 CoreSites3.
Import list.
Import QhI QbK0 QamF QsI QbK1.
Open Scope N_scope.
  Fixpoint banned_closure(n:nat)(b:list funname):list funname:=match n with O=>b|S n=>let bad:=List.map fst(List.filter(fun d=>negb(YaD Yfl9(fun f=>negb(existsb(fun g=>bool_decide(f=g))b))d))(functions guestAst))in match bad with[]=>b|_=>banned_closure n(bad++b)end end.
Definition YhiH:=banned_closure 64[strlit "set_delegation"].
Definition YhiI(f:funname):bool:=negb(existsb(fun g=>bool_decide(f=g))YhiH).
Example site_spine:checked_spine Yfl9 YhiI YflA=true/\ forallb(YaD Yfl9 YhiI)(functions guestAst)=true/\ inside_mark Yfl7 Yfl9 Yg9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YhiJ {F}(head s:state 64 F):code head=Yi ->lreach Yg9 head Y4p s ->Ya s(strlit "authority")(n2w 0).
Proof.
intros C Site;destruct selection_shapes as(_&Names&_&Slots&Shape&_).
destruct site_spine as(Spine&Closed&Inside).
assert(Mark:Yfl9 Y4p=true)by(vm_compute;reflexivity).
destruct(Y5H _ _ _ _ _ _ Inside Site Mark)as(node&t&I&Scope&Path).
assert(List.In node(List.filter Yfl7(subs Yg9)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(Eq&_)|(v& [= <-] &Rest)].
{ rewrite Shape in Eq;discriminate Eq. }
pose proof(Ydb _ _ _ _ C Scope)as Ct.
assert(Cz:code(set_var(strlit "authority")(ValWord(n2w 0))t)=Yi)by exact Ct.
pose proof(YX0 Yfl9 YhiI Closed YflA Spine _ s Y4p Cz(Y8 _ _ _ _ Rest)Mark)as P.
pose proof(Yfl2 _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
unfold Ya;rewrite Z;destruct(decide _)as[_|N];[reflexivity|exfalso;exact(N eq_refl)].
Qed.
End QcDg.
Module QcDh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ QT Qbo QcK QyN.
Import QpI SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU QsI Qe0 SiteTracker QJ.
Import QaM QpI QbK1 Qmv QT QQ Qab.
Import SourceSemantics Parameters.
Import Qlc QcK.
Import QbK1 QJ QaM QT QWx QgM QbJz.
Import alignment.
Import QaX.
Import alist.
Import extra.
Import option.
Import QT QU QaM QJ QQ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX.
Import panSem.
Import SiteTracker.
Import QT QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbo.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy Qwy Qaj QvR QkO QpM Qa7 Qe0 Qqf Qbe Qq3 CoreSites3.
Import list.
Import QhI QsI QbK1.
Import asm.
Import QQ QT QU QdH QaP Qab.
Import alignment byte.
Import SourceSemantics.
Import QT QU QkO QbX QmZ Qap Qa7.
Import MessageFields.
Import QIY QQ QtK QEr QEM QJ.
Import combin.
Import Qjy.
Import QAi QcK QQt QRa QcG QbKo QkY Qgk QfF QS7 QZJ QyN QHK QVk.
Import Qmv Q8O.
Import Qk2 Qlc QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qbo Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qwy Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QQ QT QU QaQ.
Import QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import Qb3z.
Import Qr7 Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP.
Import QnC QbJX.
Import QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef QF4 Qe0 QFt Qkm QJf QpI QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import QVk SiteTracker Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Q0l QaT Qat Qa9 Qmv Qb1Z QaM Qf0 Qlc QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx QQ Qdx QkY QZJ QcK Qb12 Qbo QhA QJ QaQ QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qap.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QT Qgk QaH QJ Qa3 QaP Qab QU.
Import Qap FrameIterationWork Qaj.
Import Qbp QaX Qcs Qef.
Import Q1E QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0 Qqf QbD6 Qarr Qee.
Import SiteTracker.
Import QbDC Qa3 Qbo Qf0 QaM Qr7.
Import Qwy Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 QbX Qqb.
Import QkY Qa7 QgI.
Import QYL QVk Qmv Qaj QiF Qef Qnj Qha QgV Qkb QiP Qap.
Import QdO Qas Qab QU QaQ Qr5 Qbe Qb3D.
Import Qhl.
Import Qa9 Qat QaT QQ QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import Qaj.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import QEx.
Import QR7 Qvr.
Import Qwz.
Import Q1E QfW Ql5.
Import MessageFields.
Import Q4b.
Import QmD QQi.
Import Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QPT.
Import QeG.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import QIY.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QmZ QkO Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QjF QBh Qj5 QaX QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import Qa7 QbM QSF.
Import QbF Qbp Qat Qhl QR6 Qbe Q8O.
Import SiteTracker QyN.
Import QiZ Qgk.
Import QaCs QbX Qdc QaH.
Import QhI QaM QiB Qlc QaMx QaQ QZJ QarB QgV Qap Q9K Qas QaT.
Import QhA.
Import Qdx Qab QJ Qbo QQ Qby QcG QU QT ProtectedGlobal QcK.
Import Qjy Qaj Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QaBF Qwy Qaj QbK1.
Open Scope N_scope.
Example bump_read_only:YmY(fun _=>false)YflC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhiK {F}(m:state 64 F)key:Ya m(strlit "authority")key ->eval m YflB=Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0)).
Proof. intros K;cbn[YflB eval];unfold Ya in K;rewrite K;reflexivity. Qed.
Lemma YhiL {F}(m t:state 64 F)o:evaluate(Seq(If YflB Yjr panLang.Skip)YflC,m)=(o,t) ->YaX o ->exists key,Ya m(strlit "authority")key.
Proof.
intros Rest Flow;unfold Ya.
destruct(FLOOKUP(locals m)(strlit "authority"))as[[[key]|vs|nm fs]|]eqn:K;[exists key;reflexivity|..].
all:assert(V:eval m YflB=None)by(cbn[YflB eval];rewrite K;reflexivity).
all:exfalso;destruct(YdI4 _ _ _ _ _ Rest)as[(r& -> &Br)|(u&Br&_)];rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite V in Br.
all:try discriminate Br.
all:injection Br as Er _;subst r;exact Flow.
Qed.
  Theorem YhiM {F}(s t:state 64 F)o(P:state 64 F->Prop)lower:mapped s -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall r m,evaluate(YFl,s)=(Some r,m) ->YaX(Some r) ->lower<=clock m ->P s ->P m) -> (forall m,evaluate(YFl,s)=(None,m) ->lower<=clock m ->P s ->P m) -> (forall m key r last,evaluate(YFl,s)=(None,m) ->Ya m(strlit "authority")key ->key<>n2w 0 ->P m ->evaluate(Yjr,m)=(r,last) ->YaX r ->lower<=clock last ->P last) ->evaluate(Y4p,s)=(o,t) ->YaX o ->lower<=clock t ->P s ->P t.
Proof.
intros Ms Same SelAbn SelNorm Body Run Flow Cut Ps.
destruct selection_shapes as(_&_&_&_&Shape&_);rewrite Shape in Run.
destruct(YdI4 _ _ _ _ _ Run)as[(r& -> &Sel)|(m&Sel&Rest)].
{ exact(SelAbn r t Sel Flow Cut Ps). }
pose proof(evaluate_clock _ _ _ _ Rest)as Cm;change(clock t<=clock m)in Cm.
pose proof(SelNorm m Sel ltac:(lia)Ps)as Pm.
pose proof(YI _ _ _ _ Sel Ms)as Mm.
destruct(YhiL m t o Rest Flow)as(key&K).
pose proof(YhiK m key K)as G.
destruct(YdI4 _ _ _ _ _ Rest)as[(r& -> &Br)|(u&Br&Bump)].
- destruct(bool_decide(key=n2w 0))eqn:Z;cbn[negb]in G.
+rewrite(YYX _ _ _ _ G)in Br;rewrite evaluate_eqn in Br;discriminate Br.
+rewrite(if_one _ _ _ _ G)in Br.
assert(Nz:key<>n2w 0)by(intros E;subst key;vm_compute in Z;discriminate Z).
exact(Body m key(Some r)t Sel K Nz Pm Br Flow Cut).
- pose proof(evaluate_clock _ _ _ _ Bump)as Cu;change(clock t<=clock u)in Cu.
assert(Pu:P u/\mapped u).
{ destruct(bool_decide(key=n2w 0))eqn:Z;cbn[negb]in G.
+rewrite(YYX _ _ _ _ G)in Br;rewrite evaluate_eqn in Br;injection Br as<-;exact(conj Pm Mm).
+rewrite(if_one _ _ _ _ G)in Br.
assert(Nz:key<>n2w 0)by(intros E;subst key;vm_compute in Z;discriminate Z).
exact(conj(Body m key None u Sel K Nz Pm Br Logic.I ltac:(lia))(YI _ _ _ _ Br Mm)). }
destruct Pu as(Pu&Mu).
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)YflC bump_read_only u t o(proj1 Mu)Bump)as Df.
destruct(evaluate_invariants _ _ _ _ Bump)as(Dm&_&Bm&_).
exact(Same u t Mu Df Dm Bm Pu).
Qed.
End QcDh.
Module QcDi.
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
Import Qat Qbi Qa0 QfS Qae QaJ QaD QaT Qa9 QN QT QJ QaQ QaR QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN Qab QaJ QN Qae Qad Qbi Qbm Qa0 QaR QlO QCf QfO QWs QeR Qht.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section InsertRead.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Local Definition alayout(s:state 64 F)(extra:word 64->N->Prop):=Ymn written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns s extra.
  End InsertRead.
Import QaT QWs.
  Lemma YhiN {F}(s t:state 64 F)bs tx msg fence first(owns P:word 64->N->Prop)hp stop:Y7 s bs tx msg fence first P ->(forall b len,owns b len ->P b len) ->Yn s hp -> (forall h old fresh warm,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s h owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Y7 t bs tx msg fence first P.
Proof.
intros RT Inc H Read Stop Al Span BG TG Dom Byte.
destruct(YBr s bs tx msg fence first hp P RT H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr0).
apply(Fr0 t stop Stop Al Span BG TG Dom Byte).
apply(Read hp old fresh warm H Bl Tl Wl).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(Inc b n0 O))].
Qed.
End QcDi.
Module QcDj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq Qf5 Qbf Qdb QT QaU Qbo QaV QcK QyN.
Import QpI SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QsI Qe0 SiteTracker QJ.
Import QaM Qaq QpI QbK1 Qmv QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import QG Qlc QcK QaU QcDJ QbK1.
Open Scope N_scope.
Definition YhiO(q:prog 64):bool:=Ybpf q||YmL q.
Example valid_body_quote:Yfm YhiO(fun f=>YLN f||arithmetic_reader 8 f)Yjr=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YhiP {F}(head last:state 64 F)r(P:state 64 F->Prop)lower:mapped head ->evaluate(Yjr,head)=(r,last) ->YaX r ->lower<=clock last -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q s o t,Ybpf q=true ->lreach Yjr head q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->P s ->P t) -> (forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->P call ->P t) ->P head ->P last.
Proof.
intros M Run Flow Cut Same Buffer Writer Old.
refine(YEx Yjr head P _ _ M Same _ _ valid_body_quote r last Old Run Flow).
- intros q Ok s o t Lex Live E Out;pose proof(Y8 _ _ _ _ Lex)as At;unfold YhiO in Ok;apply orb_true_iff in Ok as[Code|Pure].
+pose proof(YaP _ _ _ _ At)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Buffer q s o t Code Lex E Out ltac:(lia)Live).
+pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)E)D B Live).
- intros q f xs Ok Here u b ls rt o t Lex Live Enter E Out;pose proof(Y8 _ _ _ _ Lex)as At.
set(call:=set_locals ls(dec_clock u))in*;pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Fund:P call)by exact(Same u call Mu eq_refl eq_refl eq_refl Live).
apply orb_true_iff in Ok as[Write|Read].
+pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit;fold call in Visit.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Writer _ _ _ _ _ _ _ _ _ Write Lex Here Enter E Out ltac:(lia)Fund).
+destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same call t Mu(Yb3 8 f Read _ _ _ _ Look call t o(proj1 Mu)E)D B Fund).
Qed.
End QcDj.
Module QcDk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qap QbMH QJl Qc0 Qtb QbC QU QaA QB3.
Import asm.
Import extra.
Import Q5C Q7g QbMJ Qby Qab QZ Qtb QU Qac Qad Qae.
Import Parameters.
Import QbMK.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiK.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YhiQ t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If YWS YFy panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YfrW).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdO g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiK s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(YrC _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YFy s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run YWS YFy panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(YfrZ s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Yl4(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Yl4(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YfrX c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QcDk.
Module QcDl.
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
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Import QBC QaJ QaD QLc Qb3 QJq QlO QqA Qe2 QKz Q0I QcH Q8w QfO Qb4U Qb9A Qb53 QcU Qek QeX QbLN QbLO QbLP.
Import words alignment.
Import Qawo QhP Qat Qa9 Qau Qmu QdO Q78 QEf QGd QQ QT QJ QU Qae Q2U QaJ QcH QcU.
Import Parameters.
Import Qat Qpl Qa9 Qau Qae QJ QZ Qab QQ QT QU QaQ Qb53.
Import QBC QaJ QaD QLc Qb3 QKz Qax3 QcH Qek Q0I QqA QbLQ QcU QbLR QbLS QlO Q5u QbLU Qlq QTp Qb9B QcDS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YhiR {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YwK s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1i s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yo row=dst/\YaT t hp row) /\ YwK t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1j s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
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
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:YaT s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcI key(Yaw item)x ->exists b len,Yop extended peers b len/\YD b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yaw item<=dimword 64)by congruence.
destruct(Yes8 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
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
split.
{ exists top,new;split;[exact P|split;[change(Yo item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf1k s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yo item))in Same;congruence.
+unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
intros b0 l0 Piece;apply Cov;exact(YxF s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcDl.
Module QcDm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qat Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import Qby Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf.
Import QbNJ Qbe QT QJ Qab QiP QhA QaX Qa9 QaT Qat QVk.
Open Scope N_scope.
  Definition YhiS(X:word 64->N->Prop)(hp kb:word 64)(sz:N)(b:word 64)(n:N):Prop:=band_region X 0 hp b n/\(w2n b+n<=w2n kb \/w2n kb+sz<=w2n b).
    End QcDm.
Module Q1Z.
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
Import Qas Qat Qa0 Qau QfS Qae QaD QaT Qa9 QU QQ QT QJ QZ QaQ QaE QiN QdO QbE QcG Qac Qab QkS QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbM3 Qb9A QPC Qdv QaU.
Open Scope N_scope.
Definition Y1l:=Build_record_table 16 20 24 32.
Theorem YhiT {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbC en log ->YbW bs tx log bo arr floor -> (forall u v value tab,reached commit en jset u ->Yl u tx 16=Word tab ->reg u ->evaluate(jset,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf1i u tab) -> (forall u v value,reached commit en clear_storage u ->reg u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg v/\forall a,watch a ->memory v a=memory u a) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away(J&Cap)Geo Links Clear Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory en a).
refine(Y3J en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yzb en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YfrF u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Y1l tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,Y1l;cbn[List.In];tauto)ltac:(unfold Y1l;cbn;lia)Slot ltac:(vm_compute;intuition discriminate) (Links u v value tab At Slot R Eval ltac:(lia))Q Tab Ku Value R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Cover a Wa)as(b&len&O&Fit);exact(eq_trans(Cells b len a O Fit(Away a Wa))(W a Wa))].
+destruct(Clear u v value At R Eval ltac:(lia))as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Q1Z.
