From Candidate Require Import ProofBatch0086 ProofBatch0085 ProofBatch0089 ProofBatch0023 ProofBatch0058 ProofBatch0083 ProofBatch0000 ProofBatch0066 ProofBatch0007 ProofBatch0056 ProofBatch0003 ProofBatch0062 ProofBatch0054 ProofBatch0034 ProofBatch0001 ProofBatch0045 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0065 ProofBatch0057 ProofBatch0002 ProofBatch0013 ProofBatch0047 ProofBatch0094 ProofBatch0093 ProofBatch0035 ProofBatch0040 ProofBatch0077 ProofBatch0063 ProofBatch0025 ProofBatch0043 ProofBatch0006 ProofBatch0071 ProofBatch0014 ProofBatch0084 ProofBatch0004 ProofBatch0067 ProofBatch0091 ProofBatch0080 ProofBatch0078 ProofBatch0011 ProofBatch0090 ProofBatch0081 ProofBatch0021 ProofBatch0044 ProofBatch0092 ProofBatch0022 ProofBatch0012 ProofBatch0051 ProofBatch0076 ProofBatch0053 ProofBatch0029 ProofBatch0036 ProofBatch0019 ProofBatch0010 ProofBatch0009 ProofBatch0026 ProofBatch0082 ProofBatch0073 ProofBatch0064 ProofBatch0046 ProofBatch0018 ProofBatch0032 ProofBatch0037 ProofBatch0049 ProofBatch0038 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0020 ProofBatch0061 ProofBatch0041 ProofBatch0005 ProofBatch0070 ProofBatch0074 ProofBatch0060 ProofBatch0059 ProofBatch0088 ProofBatch0072 ProofBatch0008 ProofBatch0068 ProofBatch0030 ProofBatch0069 ProofBatch0031 ProofBatch0033 ProofBatch0075 ProofBatch0017 ProofBatch0087 ProofBatch0079.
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
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QbWc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qhr QYN Qju Qag Qi9 QbD QAb QQ Qbu Qhq QJ QN Qdu QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgLH {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x t K _ Dom Be _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Ydm,u) (proj1 M)eq_refl _ _ Body).
- intros addr Bound;apply Low;change(w2n Yy)with scratchStart;lia.
Qed.
End QbWc.
Module QbWd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD QbNc Q9L QD4 Qju Qas QT QU QbIO QbIP Qan Qah Qf8 Qul QQ QbF Qba Qac Qai QJ QbR Qec QgY Qab QY QaJ QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLI input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Ya1 start ws ->YbV ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YbV ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply QY.reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(Yfvl input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr(YcV ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix))as CacheZ.
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YcV last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YfxI en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(YcV z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(YcV last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(YcV u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(YcV z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.
End QbWd.
Module QbWe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbWb QbWc QbWd QD4 Qju QXo QbIX QbTO QbIQ Qtq QLt Qas QT QU QoG Qi9 Qan Qee Qaa QbD Qah QAb QaV QQ Qba Qbu Qac Qai QJ QaU QbR Qab Qaj Qbj QY QN QbHQ QG QdU Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLJ input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbV h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbV u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Work Cache Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgLG input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Root Buf Bh U P Cache Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&CacheX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgLH start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgLI input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge Work(YcV y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY)RM CodeCache Idx Order Kaddr Hi Fit Body)as CacheZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdU h ev ->YiG h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydm dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start dx C Inside)as(amount&Arg&Small).
pose proof(Y3H start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yoc h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yrh h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YcV z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbWe.
Module QbWf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR Q9L QYN Qju QXo Q7W QrV QbDm Qgu QT Ql5 QbIY QbD QaV Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj Qbv QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition copy_span {F}(x:state 64 F)ev args:=forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(load_table(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).
Lemma YgLK {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r ws item kb:YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YbV z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfO7 x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B Low Cache).
- intros;rewrite G;reflexivity.
- rewrite G;reflexivity. }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgLL {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r ws item kb:YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\YbV z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YbV u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(YfxG s t ws item kb bs pl rows n bo arr tx log builder msg fence first E D H G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgLK u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o ws item kb K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Logic.I)as(I&_&K).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End QbWf.
Module QbWg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhr QD4 QYN Qju Qov QZ QT Qag QU Qkq QZl QgH Qan QaF Qap Qah QrX Qf8 QaV QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai Qay Qct QJ Qab Qaj QtD Qgz QY Qaxc QN QJ8 QG Qao Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgLM {F} root(start s t:state 64 F)op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first:List.In op YDf ->reached root start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->let C:=fun x:state 64 F=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in let Q:=fun x=>Ya9 x ev rec/\C x in(forall h y r,reached root start(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Q y) ->evaluate(Yz,s)=(None,t) ->C t.
Proof.
intros Byte Site Fetch M Fr Lo Gap C Q Body Call.
pose proof(Yjn root start s t _(proj1 M)Site Fetch Call)as At.
set(en:=Ya2 s(n2w op))in*.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y Eq(St&K);split.
- exact(YiU x y ev rec(f_equal(@Yx F)Eq)St).
- exact(YcV x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq K). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO root start en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop At Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN root start en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop At Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Post z(set_locals(locals s)z)eq_refl(Transfer z _ Run Logic.I))).
- pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Post z entry eq_refl(Transfer z _ Run eq_refl))as((Ev&Cur&Empty&_) &Cache).
destruct(Yvn entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(YcV u t ws item kb bs pl rows n bo arr tx log builder msg fence first End _).
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first entry u _ _ D B _ Cache).
+intros key I;apply Keys;apply in_or_app;now left.
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
+intros q Bound;apply Words;lia.
Qed.
Theorem YgLN input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YPa start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcV t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgLM main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as(_&Lh).
pose proof(YcV(Yj s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
destruct(Yfvo input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq)Work(conj Ch0(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(Cy&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))Cy).
Qed.
End QbWg.
Module QbWh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QiD QbWR QbIS QZW Qas QZ QU QbD QaV QQ QJ Qab QN QVT QbWT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLO {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:YoV h ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\YoV u ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h u ev/\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros C0 Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\YoV u ws item kb bs pl rows n bo arr tx log builder msg fence first/\meter_cells h u ev/\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last).
change(Post t).
assert(Back:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Frame[(Fin&Saved&K)|(u&last&c&A&M&Buf&I&Saved&K&D&C&E&Eq)].
- left;split;[exact(Ygj h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[exact(YoN x y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Saved)|].
intros i Off;unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj Saved(conj K(conj D(conj C(conj E(eq_trans Frame Eq)))))))))). }
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YgL1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)as[(Done&Saved&K)|(u1&l1&v1&S1&M1&B1&C1&K1&Keep1&L1&R1&F1)];[left;exact(conj Done(conj Saved(YC7 h h _ ev G0 K)))|].
apply(Back _ _ F1).
pose proof(YC7 h h u1 ev G0 K1)as G1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YgL4 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&C2&K2&Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YC7 h u1 u2 ev G1 K2)as G2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YgL1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ r C2 Ms S2 B2 R2 Good)as[(Done&Saved&K)|(u3&l3&v3&S3&M3&B3&C3&K3&Keep3&L3&R3&F3)];[left;exact(conj Done(conj Saved(YC7 h u2 _ ev G2 K)))|].
apply(Back _ _ F3).
pose proof(YC7 h u2 u3 ev G2 K3)as G3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YgL1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u3 l3 h root stack ev rec tail l a b _ _ _ r C3 Ms S3 B3 R3 Good)as[(Done&Saved&K)|(u4&l4&v4&S4&M4&B4&C4&K4&Keep4&L4&R4&F4)];[left;exact(conj Done(conj Saved(YC7 h u3 _ ev G3 K)))|].
apply(Back _ _ F4).
pose proof(YC7 h u3 u4 ev G3 K4)as G4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YgL1 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u4 l4 h root stack ev rec tail l a b _ _ _ r C4 Ms S4 B4 R4 Good)as[(Done&Saved&K)|(u5&l5&v5&S5&M5&B5&C5&K5&Keep5&L5&R5&F5)];[left;exact(conj Done(conj Saved(YC7 h u4 _ ev G4 K)))|].
apply(Back _ _ F5).
pose proof(YC7 h u4 u5 ev G4 K5)as G5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YgL3 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u5 l5 h root stack ev rec tail l a b _ _(strlit "sat_word")_ _ r Ar6 C5 Ms S5 B5 R5 Good)as[(Done&Saved&K)|(u6&l6&v6&S6&M6&B6&C6&K6&Keep6&L6&R6&F6)];[left;exact(conj Done(conj Saved(YC7 h u5 _ ev G5 K)))|].
apply(Back _ _ F6).
pose proof(YC7 h u5 u6 ev G5 K6)as G6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YgL3 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u6 l6 h root stack ev rec tail l a b _ _(strlit "words_of")_ _ r Ar7 C6 Ms S6 B6 R6 Good)as[(Done&Saved&K)|(u7&l7&v7&S7&M7&B7&C7&K7&Keep7&L7&R7&F7)];[left;exact(conj Done(conj Saved(YC7 h u6 _ ev G6 K)))|].
apply(Back _ _ F7).
pose proof(YC7 h u6 u7 ev G6 K7)as G7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YgL3 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u7 l7 h root stack ev rec tail l a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 C7 Ms S7 B7 R7 Good)as[(Done&Saved&K)|(u8&l8&v8&S8&M8&B8&C8&K8&Keep8&L8&R8&F8)];[left;exact(conj Done(conj Saved(YC7 h u7 _ ev G7 K)))|].
apply(Back _ _ F8).
pose proof(YC7 h u7 u8 ev G7 K8)as G8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YgL2 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u8 l8 h root stack ev rec tail l a b _ _ _ _ r C8 Ms S8 B8 R8 Good)as[(Done&Saved&K)|(u9&l9&v9&S9&M9&B9&C9&K9&Keep9&L9&R9&F9)];[left;exact(conj Done(conj Saved(YC7 h u8 _ ev G8 K)))|].
apply(Back _ _ F9).
pose proof(YC7 h u8 u9 ev G8 K9)as G9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YgL3 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u9 l9 h root stack ev rec tail l a b _ _(strlit "add_sat")_ _ r Ar10 C9 Ms S9 B9 R9 Good)as[(Done&Saved&K)|(u10&l10&v10&S10&M10&B10&C10&K10&Keep10&L10&R10&F10)];[left;exact(conj Done(conj Saved(YC7 h u9 _ ev G9 K)))|].
apply(Back _ _ F10).
pose proof(YC7 h u9 u10 ev G9 K10)as G10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact C10|];split;[exact G10|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbWh.
Module QbWi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Qtq QLt QbIM Qs6 Qas Qgu QZ QU Qaw Qee Qc0 QbD Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar QVT QbWU QbWh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLP input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YoV h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(YdU h ev ->YiG h t ev rec) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YoV u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(YdU h ev ->YiG h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Cache Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdU h ev ->YiG h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YgLO h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb Cache Ms Buf Bh Run0 Good)as[(Done&Saved&K)|(u3&l3&c&S3&M3&Buf3&B3&Cache3&K3&A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact Saved|intro Al;exact(Yrh h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
assert(G3:YdU h ev ->YiG h u3 ev rec)by(intro Al;exact(Yrh h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeo(effect_function Yux 2)Ye7=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YoN l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first Ye7 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). }
intro Al;apply(Yoc h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YIx h u3 l3 ev rec(G3 Al)(YFH Ye7 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first Ye7 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgL7 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Cache5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yrh h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YIx h u3 u4 ev rec(G3 Al)(YFH Ye7 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbWi.
Module QbWj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qhr QYN Qag Qi9 QbD QAb QQ Qbu Qhq QJ QN Qdu QG Qar Qad QVT QbWT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QyT Qas Qat.
Section Data.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YgLQ(s t:state 64 F): (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep(P&Cache);split.
- apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache P).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- exact(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first s t Keys Ws D B Keep Cache).
Qed.
End Data.
Lemma YgLR {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YgLQ ws item kb bs pl rows n bo arr tx log builder msg fence first x t K _ Dom Be _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Ydm,u) (proj1 M)eq_refl _ _ Body).
- intros addr Bound;apply Low;change(w2n Yy)with scratchStart;lia.
Qed.
End QbWj.
Module QbWk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo QbIX QbTO QbIQ Qtq QLt Qas QT QU QoG Qi9 Qan Qee Qaa QbD Qah QAb QaV QQ Qba Qbu Qac Qai QJ QaU QbR Qab Qaj Qbj QY QN QbHQ QG QdU Qak Qar Qad QVT QbWT QbWX QbWi QbWj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLS input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YoV h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YoV u ws item kb bs pl rows n bo arr tx log builder msg fence first/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Work Cache Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgLP input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Root Buf Bh U P Cache Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&CacheX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgLR start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgLC input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge Work(YoN y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY)RM CodeCache Idx Order Kaddr Hi Fit Body)as CacheZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdU h ev ->YiG h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydm dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start dx C Inside)as(amount&Arg&Small).
pose proof(Y3H start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yoc h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yrh h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YoN z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbWk.
Module QbWl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Q7W QrV QbDm Qgu QT Ql5 QbIY QbD QaV Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj Qbv QN Qkc QdU Qak QVT QbWj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition copy_span {F}(x:state 64 F)ev args:=forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(load_table(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).
Lemma YgLT {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r ws item kb:YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YoV z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfO7 x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
refine(YgLQ ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B Low Cache).
- intros;rewrite G;reflexivity.
- rewrite G;reflexivity. }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgLU {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r ws item kb:YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\YoV z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YoV u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(YgKu s t ws item kb bs pl rows n bo arr tx log builder msg fence first E D H G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgLT u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o ws item kb K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Cache))E Logic.I)as(I&_&K).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End QbWl.
Module QbWm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QbWf QbWg QbTT QbTU Q7W QT Qkq Qan QaF QaG QbD Qah QrX QaV QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai Qct Qaq QJ QaU QbR Qab Qaj QY QN QG QdU.
Import QVT QbWD QbWk QbWl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgLV input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Ya1 start ws ->YoV h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya9 y ev rec/\YoV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgLS input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgLU u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiU last y ev rec(f_equal(@Yx _)Frame)St)(YoN last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.
Theorem YgLW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->Ya1 start ws ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Work Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgKX main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YoN s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
exact(YgLV input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Work Ch0 Run Good).
Qed.
End QbWm.
Module QbWn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo QbIS Qtq QLt QMm QFa QbWO QbIM Qs6 Qas Qgu QZ QU Qaw Qvo Qee Qc0 QbD Qah QrX QaE QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLX input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(YdU h ev ->YiG h t ev rec) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(YdU h ev ->YiG h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Before After Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdU h ev ->YiG h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YffR h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YzW h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|intro Al;exact(Yrh h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YzW h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(G3:YdU h ev ->YiG h u3 ev rec)by(intro Al;exact(Yrh h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeo(effect_function Yux 2)Ye7=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(Yc2 l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(Yfex Ye7 u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
intro Al;apply(Yoc h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YIx h u3 l3 ev rec(G3 Al)(YFH Ye7 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(Yfex Ye7 u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgKm u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yrh h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YIx h u3 u4 ev rec(G3 Al)(YFH Ye7 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbWn.
Module Q0y.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QFa Qag Qi9 QRd Qvo QbD QAb QaE QQ Qbu Qhq QJ Qb5m QN Qdu QG Qae Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Example expand_counter_frame:List.Forall YdFo rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold YdFo;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YgLY {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv floor kbuf address lo items:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN x t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Rows _ _ Before After).
- constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros addr End;apply Low;exact(N.le_trans _ _ _ End Max).
- intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed&Ok).
exact(Yao key YdFi Closed(Ydm,u) (proj1 M)Ok _ t Body).
Qed.
End Q0y.
Module QbWo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo QbWn QbIX Q0y QbTO QbWM QbIQ Qtq QLt QFa Qas QT QU QoG Qi9 Qan Qvo Qee Qaa QbD Qah QAb QaE QaV QQ Qba Qbu Qac Qai QJ QaU Qab Qaj Qbj QY QN QbHQ QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgLZ input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgLX input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D Root Buf Bh U P Before After Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgLY start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgKj input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After(Yc2 y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdU h ev ->YiG h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydm dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start dx C Inside)as(amount&Arg&Small).
pose proof(Y3H start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yoc h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yrh h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(Yc2 z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbWo.
Module QbWp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Q7W QMm QFa QrV QbDm Qgu QT Ql5 QbIY Qvo QbD QaE QaV Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj Qbv QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition copy_span {F}(x:state 64 F)ev args:=forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(load_table(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).
Lemma YgLa {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r floor kbuf address lo items:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YbN z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Before After Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfO7 x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(YzW x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgLb {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r floor kbuf address lo items:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\YbN z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(YzW s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgLa u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o floor kbuf address lo items Before After K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(Yfex copy_pc y z ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items CheckPC My Fr St R Lf Before After K).
Qed.
End QbWp.
Module QbWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QbWo QbTT QbTU Q7W QbWp QbNd QFa QT Qkq Qan Qvo QaF QaG QbD Qah QrX QaE QaV QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai Qct Qaq QJ QaU Qab Qaj QY QN QG QdU Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgLc input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya9 y ev rec/\YbN y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgLZ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D Sys Site Time Order Bh Live Floor U V Before KeyGap After Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgLb u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r floor kbuf address lo items Before After Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiU last y ev rec(f_equal(@Yx _)Frame)St)(Yc2 last y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame Cl)).
Qed.
Theorem YgLd input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(Yfvs main sys s t root stack ev rec tail 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 8)At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
destruct(YgLc input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Ch0 Run Good)as(Stack&Ry);exact(conj Ry Stack).
Qed.
End QbWq.
Module QbWr.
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
Import QmW QbU8 QE5 Qas QT Qan QaF QaG Qzs QaE QoL QQ QaH Qbc Qai QJ QY QN QG Qaz QbWm QbWq.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YgLe input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n(YE bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint KeyGap(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgLW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(YgLd input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0 D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After Live).
Qed.
End QbWr.
Module QbWs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW Qas QT FrameIterationWork Qa3 Qap Qbp QaP QaH Qb7 Qb4 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import BBCopy QmW QA1 Qas QT QaE QaH Qb4 QJ QN.
Import QE5 QyT QD4 QFa.
Import HostMemory.
Lemma Yj6 {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj y=Yj x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Eq(ws&item&L&Work&PW&Placed&Loc&C&Sep&Rows).
exists ws,item,L;refine(conj Work(conj PW(conj(Ypg x y ws bs Eq Placed)(conj Loc(conj _(conj Sep _)))))).
- exact(YcV x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq C).
- exact(Yc2 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After Eq Rows).
Qed.
Import QbU7 Qpr.
Definition storage_pending {F}(a:state 64 F)(op:word 8):Prop:= ~Ye6 a op/\List.In(w2n op)YgF1.
Import ListNotations.
Lemma YgLf v: ~(v=49 \/v=63 \/v=59) ->v<>60 ->(v=93 \/List.In v YgHL) ->List.In v YgF1.
Proof.
intros Other Copy Cases.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::YgF1))(93::YgHL)=true)by(vm_compute;reflexivity).
assert(I:List.In v(93::YgHL))by(destruct Cases as[->|I];[now left|now right]).
pose proof(proj1(forallb_forall _ _)Check v I)as H.
apply existsb_exists in H as(n&In&E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|[Eq|[Eq|[Eq|In]]]];[exfalso;apply Other;left;auto|exfalso;apply Other;right;left;auto|exfalso;apply Other;right;right;auto|congruence|exact In].
Qed.
    Inductive layout_trace {F}(head:state 64 F)(C:state 64 F->Prop):state 64 F ->Prop:= |layout_initial:layout_trace head C(Ydf head) |layout_next x y:layout_trace head C x ->Qbp.driver_prefix head x ->Yam Yap x=true ->C x ->evaluate(YR,dec_clock x)=(None,y) ->layout_trace head C y.
Definition YgLg {F}(head:state 64 F)(C:state 64 F->Prop)(a b:state 64 F):=exists pre,layout_trace head C pre/\Yam Yap pre=true/\ Yj a=Yj(dec_clock pre) /\clock b<clock pre.
Import QbU7.
End QbWs.
Module QbWt.
Import asm.
Import Qbv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD QmW Qiq Qas QT Qag QU FrameIterationWork Qa3 Qap Qbp QeR QaP QQ QaH Qct QJ Qab QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QyT QE5 QFa Qb56 QaE.
Import QN QU Qap QQ QJ Qaa QaG QaQ QcI QvD QoL Qa4 QzB QSh Qcf QbI QA1 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qby Qdu QPW Qad.
Section StorageSuffix.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Definition storage_keys:=strlit "ws"::(Ynv++rollback_counter_keys).
Lemma YgLh(a b:state 64 F):memaddrs b=memaddrs a ->be b=be a -> (forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) -> (forall q,w2n q+8<=scratchStart ->memory b q=memory a q) ->Layout a ->Layout b.
Proof.
intros D B Keep Words(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k Ynv ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall q,w2n q+8<=w2n hp ->memory b q=memory a q)by(intros;apply Words;change(w2n Yy)with scratchStart in Max;lia).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhg a b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(YxN a b hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yjd a b hp hp ws item R(N.le_refl _)_ D B _).
*apply Keep;now left.
*intros c len q Seg Fit;apply W.
pose proof(Yl7 a hp ws item L R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(Ysg a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Lay Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;cbn;tauto.
*apply Keys;cbn;tauto.
*intros q Cell;apply W;exact(YuH a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Lay q Cell).
Qed.
Lemma YgLi(a b:state 64 F)parent previous:Yj b=Yj(YfY a parent previous) ->Layout a ->Layout b.
Proof.
intros Eq;apply YgLh.
- exact(f_equal(@memaddrs _ _)Eq).
- exact(f_equal(@be _ _)Eq).
- intros k InK;rewrite(f_equal(@globals _ _)Eq:globals b=globals(YfY a parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,Ynv,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros q _;exact(f_equal(fun z:state 64 F=>memory z q)Eq).
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgLj(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->Yyr s scratchStart hi ->evaluate(YtP,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(YdeT s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YgLh;[exact Dom|exact Be|exact Keys|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgLk(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yj3,s)=(r,t) ->Layout s ->Layout t.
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
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply YgLh;[exact Dom|exact Be|exact Keys|intros;apply HK;lia|exact Gi].
Qed.
End StorageSuffix.
Import QtL QL2 Qmt QcL QCd QAJ QCo Qag Qcu QaG.
Section Dispatch.
Context {F:Type}(initial:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let Good:=fun s=>storage_layout initial s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YgLl root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->hi+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart hi)) ->evaluate(Yj4,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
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
+exact(YgLj initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t hi(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YgLm root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH ev ->YF s ev ->hi+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart hi)) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YgLl root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgLk initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t ev _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
Import QbS4 Qc8 Qcs QbWs.
Theorem YgLn(s t:state 64 F)child rec parent previous kind message result:mapped s ->Good s ->Ya9 s child rec ->Yju s rec parent previous kind message ->kind<>n2w 2 ->YH parent -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) -> (forall u,Yj u=Yj(YfY s parent previous) ->reached finish_body s YeJ u ->YF u parent ->Ya u(strlit "kind")kind ->Ya u(strlit "child")child ->Ya u(strlit "msg")message ->Ya u(strlit "out_start")(load_table(memory s)rec 72) ->Ya u(strlit "out_size")(load_table(memory s)rec 80) ->mapped u ->Good u ->forall p v o,(p=YjW \/p=YlG) ->reached finish_body s p u ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good v/\(o=None ->Yyr v scratchStart(w2n parent))) ->Good t.
Proof.
intros M Gs Stack Link Kind Fr Flow Run Arms.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Gu:Good u)by exact(YgLi initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Gs).
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
apply(Yj6 initial last t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(eq_sym End)).
exact(YgLm finish_body s u last kind parent result(w2n parent)Mu Ki Kind At Fr Ev ltac:(change(dimword 64)with 18446744073709551616;lia) (Arms u Frame At Ev Ki Ch Ms Off Size Mu Gu)Flow Dispatch).
Qed.
End Dispatch.
End QbWt.
Module QbWu.
Import QZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD Qiq Qas QT FrameIterationWork Qa3 Qap Qbp QaP QaH QJ Qab QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QN Qap QJ QaQ QoL QA1 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qby QPW Qmi QbWt Qat QcF QgR QcD Qmj QbOf QI8 Qey.
Lemma YgLo {F}(ep en u:state 64 F)parent previous ws item w q:Yj en=Yj ep ->Yj u=Yj(YfY en parent previous) ->Yay ep ws item ->Yay u w q ->q=item.
Proof.
intros Same Frame(h&_&_&_&_&C) (stop&_&_&_&_&Key& (_&Slot) &_&_&B&W&S&T).
assert(Mem:memory u=memory ep)by exact(eq_trans(f_equal(@memory _ _)Frame) (f_equal(@memory _ _)Same)).
assert(G:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals ep)(strlit "ws")).
{ rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY en parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite<-(f_equal(@globals _ _)Same:globals en=globals ep);reflexivity. }
destruct(Yjd ep u h h ws item C(N.le_refl _)G(eq_trans(f_equal(@memaddrs _ _)Frame) (f_equal(@memaddrs _ _)Same)) (eq_trans(f_equal(@be _ _)Frame) (f_equal(@be _ _)Same))ltac:(intros;now rewrite Mem))as(K& (_&P) &_&_&B' &W' &S' &T').
rewrite K in Key;injection Key as<-.
refine(Yba u stop h q item(conj B(conj W(conj S(YL9 _ _ _ _ _ _ T)))) (conj B'(conj W'(conj S'(YL9 _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition YgLp {F}(s:state 64 F)parent(msg:word 64):Prop:=exists ws item b len c k,Yay s ws item/\YcF s parent b len/\ YV item c k/\w2n msg+176<=w2n b/\w2n msg+176<=w2n c/\~YU b len c k.
Lemma YgLq {F}(x ep en u:state 64 F)parent previous bs tx msg fence first pl ws item:Yj en=Yj ep ->Yj u=Yj(YfY en parent previous) ->Yay x ws item ->Yay ep ws item ->YlC pl bs msg item ->w2n bs<=w2n msg ->Ykl en bs tx msg fence first parent ->Ycx u bs tx msg fence first[(parent,previous)] -> (forall b len,YcF en parent b len ->YcF x parent b len) ->forall w q,Yay u w q ->~Yau(YcF u parent)q ->YgLp x parent msg.
Proof.
intros Same Frame Old New Loc Low Log(owns&_&Del)Back w q C Fail.
pose proof(YgLo ep en u parent previous ws item w q Same Frame New C)as E;subst q.
apply NNPP;intro No;apply Fail.
intros b len c k Alloc Seg;apply NNPP;intro Bad;apply No.
assert(Mem:memory u=memory en)by exact(f_equal(@memory _ _)Frame).
assert(A:YcF en parent b len).
{ unfold YcF,YeY,Yl in Alloc|-*;now rewrite Mem in Alloc. }
assert(High:w2n msg+176<=w2n b).
{ destruct Alloc as[D|V];[exact(proj2(Del parent previous(or_introl eq_refl)b len D))|].
destruct V as(l&cap&Slot&Data&Size&Small&Heap&_).
unfold Yl in Slot,Data,Size;rewrite Mem in Slot,Data,Size.
exact(proj1(Log l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,c,k;refine(conj Old(conj(Back b len A)(conj Seg(conj High(conj _ Bad))))).
destruct(Loc c k Seg)as[(_&End)|OK];[exfalso;apply Bad;right;lia|exact OK].
Qed.
End QbWu.
Module Qe5.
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
Import QN Qat QcF.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbWu QbTL QbUA QE5 QcD Qpg QZ QaG QcF QgR Qau.
Lemma live_cache_unique {F}(s:state 64 F)ws item w q:Yay s ws item ->Yay s w q ->w=ws/\q=item.
Proof.
intros(top&_&_&_&_&K& (_&P) &_&_&B' &W' &S' &T') (stop&_&_&_&_&Key& (_&Slot) &_&_&B&W&S&T).
rewrite K in Key;injection Key as<-;split;[reflexivity|].
refine(Yba s stop top q item(conj B(conj W(conj S(YL9 _ _ _ _ _ _ T)))) (conj B'(conj W'(conj S'(YL9 _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition YgLr {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=YgDm s bs pl rows n bo arr tx log buf address msg fence first lo \/exists ev,YF s ev/\YgLp s ev msg.
Lemma YgLs {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YgDS s -> ~YgHR s bs pl rows n bo arr tx log buf address msg fence first lo ->YgLr s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(ws&item&L&_&_&Placed&Loc&Prefix&_)Heap Bad.
destruct(classic(YgDl s bs pl rows n bo arr tx log buf address msg fence first lo))as[Ready|Missing].
2:{ left;exact(YgDn s bs pl rows n bo arr tx log buf address msg fence first lo Missing). }
right;apply NNPP;intro No;apply Bad;split;[|exact Ready].
destruct Ready as[Scratch|(Res&_)];[contradiction|].
split;[exact Res|].
intros ev Act l data cap Slot Data Size Small D w q C b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)C)as(-> & ->).
destruct(Res ev Act l data cap Slot Data Size Small D)as(High&_).
pose proof Prefix as((h&_&_&_&_&_& (_&WordAt) &_&Earlier&_) &_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_).
destruct Seg as[(-> & ->)|Seg].
- destruct Placed as(lo0&hi&_&tab&_&_&_&_&Id&End&_).
unfold Yl in WordAt;rewrite Id in WordAt;injection WordAt as Eq;subst tab;left;lia.
- destruct(Loc b len Seg)as[(_&Early)|Late];[left;lia|].
apply NNPP;intro Conflict;apply No;exists ev;split;[exact Act|].
exists ws,item,data,(8*cap),b,len;split;[exact(proj1 Prefix)|split].
+right;exists l,cap;auto 8.
+refine(conj Seg(conj High(conj Late _)));unfold YU in*;tauto.
Qed.
End Qe5.
Module QbWv.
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
Import QN Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbOx QbTL Qpv QoZ Qp2 QbTJ QbSI Qe5 QbWu QaG Qas QbJ QbRL.
Section Logs.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Safe:=(fun ev=>packet_live s s ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YgLt ev parent:Safe ev ->Safe parent ->YgDf s ev parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Active Parent.
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Active)as(L&A&Left).
destruct(YN6 s s parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Parent)as(R&B&Right).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L R A B)as(keep&Rows&Sub).
exists keep;split;[exact Rows|split].
- intros q I;exact(Left q(proj1(Sub q I))).
- intros q I;exact(Right q(proj2(Sub q I))).
Qed.
Definition active_log_packet:Prop:=log_ready s bs tx msg fence first/\forall ev,YF s ev ->Safe ev.
Lemma YgLu:active_log_packet ->YgDl s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Res&Active);right;split;[exact Res|right].
intros ev E;exact(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev E)).
Qed.
Lemma YgLv:active_log_packet -> (forall ev rec tail,YaC s ev rec tail ->YXn s ev tail/\Y4E s tail bs pl rows n bo arr tx log buf address msg fence first lo) ->YgDi s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Res&Active)Tail;split;[exact Res|].
intros ev rec tail Chain;destruct(Tail ev rec tail Chain)as(Away&Parents).
split;[exact Away|intros parent prev I].
exact(YgLt ev parent(Active ev(proj1 Chain))(Parents parent prev I)).
Qed.
Lemma YgLw:active_log_packet -> (forall ev,YF s ev ->~YgLp s ev msg) -> ~YgLr s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Active Clear[(Bad&_)|(ev&E&Hit)].
- exact(Bad(YgLu Active)).
- exact(Clear ev E Hit).
Qed.
End Logs.
End QbWv.
Module QbWw.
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
Import QN QzU Qat QbOw.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q8h QbWv Qpg QbWu QaG Qas Qey Qb4 Qmj.
Lemma YgLx {F}(s:state 64 F):Ycs s ->YJF s ->YgDS s.
Proof.
intros(_&rec&_&_&_&_&Cur&_)Fields ev A l data Slot Data.
destruct(Fields ev rec A Cur)as(q&_&_&Name&_&_&High).
rewrite Slot in Name;injection Name as<-;exact(High data Data).
Qed.
Lemma YgLy {F}(s:state 64 F):Ycs s ->YJF s ->forall ev,YF s ev ->forall b len,~YcF s ev b len.
Proof.
intros Placed Fields ev A b len[Del|(l&cap&Slot&Data&_&_&Heap&_)].
- destruct Placed as(_&rec&_&_&_&_&Cur&_).
destruct(Fields ev rec A Cur)as(q&_&_&Name&Scr&_).
exact(YfHJ s ev b len Scr Del).
- pose proof(YgLx s Placed Fields ev A l b Slot Data);lia.
Qed.
Definition Yge {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=active_log_packet s bs pl rows n bo arr tx log buf address msg fence first lo/\ (forall ev,YF s ev ->~YgLp s ev msg) /\YfzX s.
Lemma YgLz {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Ycs s ->YJF s ->Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Placed Fields(prior&R&Low).
pose proof(YgLy s Placed Fields)as Empty.
split;[split|split].
3: { intros ev A(ws&item&b&len&c&k&_&Alloc&_);exact(Empty ev A b len Alloc). }
3: { intros ev A l data Slot Data Tiny.
destruct Placed as(_&rec&_&_&_&_&Cur&_).
destruct(Fields ev rec A Cur)as(q&_&_&Name&_&Four&_).
rewrite Slot in Name;injection Name as<-. rewrite Four in Tiny;discriminate. }
- intros ev A l data cap Slot Data Size Small Heap.
pose proof(YgLx s Placed Fields ev A l data Slot Data);lia.
- intros ev A;exists prior;split;[exact R|split;[exact Low|]].
intros hp q P Ready Reg b len c k Alloc;exfalso;exact(Empty ev A b len Alloc).
Qed.
End QbWw.
Module QbWx.
Import Qab.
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
Import QN Qat QbOw.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaG Qas Qmj QZ.
Import QbWw Qp2 QbSI QcD Qmi Qaj Qbp Qa3 FrameIterationWork QaH QaP.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yw3(s t:state 64 F):Yj t=Yj s ->Good s ->Good t.
Proof.
intros Frame((Logs&Packets) &Clear&Capacity).
assert(Mem:memory t=memory s)by exact(f_equal(@memory _ _)Frame).
assert(G:globals t=globals s)by exact(f_equal(@globals _ _)Frame).
assert(Active:forall ev,YF t ev ->YF s ev)by(unfold YF;now rewrite G).
split;[split|split].
4:{ change(YfzX(Yj t));rewrite Frame;exact Capacity. }
- intros ev E;exact(Yta s t bs tx msg fence first ev Frame(Logs ev(Active ev E))).
- intros ev E.
assert(Sep:Y4E s[(ev,ev)]bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros p r[Eq|[]];injection Eq as<- <-;exact(Packets ev(Active ev E)). }
exact(Yg9a s t _ bs pl rows n bo arr tx log buf address msg fence first lo Frame Sep ev ev(or_introl eq_refl)).
- intros ev E(ws&item&b&len&c&k&Cache&Alloc&Rest).
apply(Clear ev(Active ev E));exists ws,item,b,len,c,k.
split;[|split;[|exact Rest]].
+refine(Ypm t s ws item Cache _(eq_sym(f_equal(@memaddrs _ _)Frame)) (eq_sym(f_equal(@be _ _)Frame))).
unfold Yx;now rewrite Mem,G.
+unfold YcF,YeY,Yl in Alloc|-*;now rewrite Mem in Alloc.
Qed.
Definition YgM0(head:state 64 F)cut(C:state 64 F->Prop):Prop:=exists x y,Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yam Yap y=true/\ cut<=clock y/\C x/\Good(dec_clock x) /\~Good y.
Import QbWs.
End Head.
End QbWx.
Module QbWy.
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
Import QbWx QbWw QbWs FrameIterationWork Qa3 Qbp QaP Qb7 QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Inductive layout_path(C:S->Prop):S->S->Prop:= |layout_here x:layout_path C x x|layout_cons x y z:C x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->layout_path C y z ->layout_path C x z.
Lemma YgM1(head:S)C pre(T:layout_trace head C pre):layout_path C(Ydf head)pre.
Proof.
assert(Back:forall z,layout_path C pre z ->layout_path C(Ydf head)z).
{ induction T as[|x y P IH _ On H Step];intros z Tail;[exact Tail|].
exact(IH z(layout_cons C x y z H On Step Tail)). }
exact(Back pre(layout_here C pre)).
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
End Head.
End QbWy.
Module QbWz.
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
Import QbWx QbWw QbWy QbSh QE5 QbWs Qas QZ Qmj FrameIterationWork QaG Qbp Qb7 Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YgM2 head(C:S->Prop)pre x:layout_trace head C pre ->Qbp.driver_prefix head x ->C pre ->clock pre<=clock x ->C x.
Proof.
intros T P End.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(YgM1 _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(Yfo u On)as(w&G&Pos&Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(YR,dec_clock u)=(None,?y) |- _=>first[exact H|congruence]end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;assumption.
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
  Definition YJ3(y:state 64 F):Prop:=exists ev,YF y ev/\ ((exists b len,YcF y ev b len) \/exists l data,Yl y ev 88=panSem.Word l/\Yl y l 0=panSem.Word data/\ Yl y l 16=panSem.Word(n2w 1)).
Lemma YgM3 start y kb:storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~Good y ->YJ3 y.
Proof.
intros(ws&item&L&_&_&_&_&_&_&Rows)Bad.
apply NNPP;intro None0.
assert(Empty:forall ev,YF y ev ->forall b len,~YcF y ev b len).
{ intros ev A b len Hit;apply None0;exists ev;split;[exact A|left;now exists b,len]. }
apply Bad;split;[split|split].
- intros ev A q data cap Slot Data Size Small Heap.
exfalso;apply(Empty ev A data(8*cap));right;exists q,cap;auto 8.
- intros ev A.
refine(Y8k y ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Rows _).
intros r I b len c k Alloc;exfalso;exact(Empty ev A b len Alloc).
- intros ev A(w&row&b&len&c&k&_&Alloc&_);exact(Empty ev A b len Alloc).
- intros ev A q data Slot Data Tiny;apply None0;exists ev;split;[exact A|right;exists q,data;auto].
Qed.
End Head.
End QbWz.
Module QbX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWz Qr8 QZ QT Qag QbBn QbBm Qcu Qil Qaa Qap QaG QQ QwM Qac Qaf QJ Qey QN QG QvO.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Opaque evaluate Yi.
Local Example ev_check:keeps_key(strlit "ev")YnL emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Import lemmas.
Definition YgM4 {F}(x:state 64 F)ev:Prop:=exists l data,scratchStart<=w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev/\ Yl x ev 88=panSem.Word l/\Yl x l 0=panSem.Word data/\Yl x l 16=panSem.Word(n2w 4).
Lemma YgM5 {F}(x:state 64 F)ev:YF x ev ->YgM4 x ev -> (forall a,YeP x ev a ->scratchStart<=w2n a) ->~YJ3 x.
Proof.
intros E(l&data&Low&_&_&Slot&Data&Size)Scr(e&Act&Case).
unfold YF in E,Act;rewrite E in Act;injection Act as<-.
destruct Case as[(b&len& [Del|(q&cap&Name&Read&_&_&Heap&_)])|(q&b&Name&_&Tiny)].
- exact(YfHJ x ev b len Scr Del).
- rewrite Slot in Name;injection Name as<-;rewrite Data in Read;injection Read as<-;lia.
- rewrite Slot in Name;injection Name as<-;rewrite Size in Tiny;discriminate.
Qed.
Lemma YgM6 input ctxt s0 k en t ev rv(cut l data:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->w2n cut<w2n data ->w2n data+32<=w2n l ->w2n l+24<=w2n ev ->Yl en ev 88=panSem.Word l ->Yl en l 0=panSem.Word data ->Yl en l 8=panSem.Word(n2w 0) ->Yl en l 16=panSem.Word(n2w 4) ->scratchStart<=w2n cut ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Yl t ev 88=panSem.Word l/\Yl t l 0=panSem.Word data/\Yl t l 16=panSem.Word(n2w 4).
Proof.
intros D start M Enter Fr Ev Low Buf Header Slot Data Count Size High Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfEQ en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- unfold Yl;rewrite(f_equal fst Same:memory t=memory en);auto.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall u i,w2n u<=w2n ev ->i<=88 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall a,scratchStart<=w2n a ->memory x a=memory en a).
{ intros a A;exact(YfEP input ctxt s0 k en x log_site log_args a D(proj1 M)Enter A At(conj eq_refl eq_refl)). }
assert(W:forall a,w2n l<=w2n a ->w2n a<>w2n l+8 ->memory t a=memory en a).
{ intros a L N;rewrite(f_equal fst Same:memory t=memory z),<-(K a ltac:(lia)).
refine(YcNi(set_locals ls(dec_clock x))z ev entry l data(n2w 0)(n2w 4)v Cx Name Log _ _ _ _ ltac:(change(0<4);lia)Ex a _ _).
1-4:unfold Yl;change(memory(set_locals ls(dec_clock x)))with(memory x);rewrite K by(rewrite Off by lia;lia);assumption.
- intro Eq;subst a;rewrite Off in N by lia;lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia. }
unfold Yl;rewrite !W by(rewrite Off by lia;lia);auto.
Qed.
End QbX0.
Module QbX1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QbWz QbX0 QZ QT Qag Qa4 QgH QdX Qh6 Qcu Qil QbQ Qap QfB Qam QaG QbCE QbP QaV Qbo QQ QlX QwM Qac Qf5 QbC7 Q8R QdI QbCI QZZ QbB0 QiX Qaf QJ QbK Qab Qaj Qdx QY QN QG QbB4 Qk1 QA9 QfP Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgM7 input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yly mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->evaluate(Yly,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yez Yly mid P Yly).
{ refine(YAr _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(YgH _ YbTF p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbTF _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yia,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yia ls rt)by(exists vs;auto).
split.
*pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YnL(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YfGz input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y5R a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
Theorem YgM8 input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->Yl en ev 112=panSem.Word msg ->YiP en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8k en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(Y0w en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yly mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YgM7 input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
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
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgM9 input ctxt s0 k s t ev rec ret cut msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcG s ev rec -> (forall a,YeP s ev a ->scratchStart<=w2n a) -> (forall a,YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yl s ev 112=panSem.Word msg ->YiP s msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yhy s ev cut ->scratchStart<=w2n cut ->~YJ3 t.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YW9 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfHE s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yfq ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
assert(ActEn:YF en ev)by(unfold YF;rewrite Glo;exact Ev).
assert(Q:YiP en msg).
{ destruct Quiet as(flag&Read&Q);exists flag;split;[unfold Yl;rewrite Mem;exact Read|].
rewrite Mem,(f_equal memaddrs Entry:memaddrs en=memaddrs s),(f_equal structs Entry:structs en=structs s);exact Q. }
assert(PtrEn:Yl en ev 112=panSem.Word msg)by(unfold Yl;rewrite Mem;exact Ptr).
assert(Hpz:exists hp,Yn s hp)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap s _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
assert(Keep:forall a,YeP s ev a ->memory t a=memory s a).
{ intros a A;rewrite(Kt a(Yf9S s ev rec hp a(YfC s ev rec Pk)Fr Hpz Rlow A)).
assert(Observed:YfGj ev a).
{ destruct(Out a A)as[->|[->|Side]];[right;exists 88;auto|right;exists 136;auto|left;left;exact Side]. }
rewrite(YgM8 input ctxt s0 k en ev msg a rr z D Ren ActEn Fr(Scr a A)Observed PtrEn Q B Flow),Mem;reflexivity. }
assert(ActT:YF t ev).
{ unfold YF;rewrite<-Ev;exact(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run). }
apply(YgM5 t ev ActT).
- destruct Fresh as(l&data&Lo&Buf&Header&Slot&Data&_&Cap).
exists l,data;split;[lia|split;[exact Buf|split;[exact Header|]]].
assert(Name:YeP s ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
assert(Fields:forall i,List.In i[0;16] ->YeP s ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact Slot|exists i;cbn in I|-*;tauto]).
unfold Yl;rewrite(Keep _ Name),(Keep _(Fields 0 ltac:(cbn;auto))),(Keep _(Fields 16 ltac:(cbn;auto)));auto.
- intros a A;exact(Scr a(YfHB s t ev rec a Pk Keep A)).
Qed.
End QbX1.
Module QbX2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX0 QZ QT Qag Qca Qil Qaa Qap QfB QaG QVF QbCE QaV QQ QlX Qf2 QwM Qf5 QjF QbBq QdI QbCI Qaf Qaq QJ Q0S QY QG Qj9.
Open Scope N_scope.
Local Opaque evaluate.
Local Example writer_bodies:bodyof(strlit "run_precompile")=Yia/\ bodyof(strlit "emit_transfer_log")=Yh guestFn_emit_transfer_log/\YeU(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
Theorem YgMA input ctxt s0 k p z rr ev rec cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcG p ev rec -> (forall a,YeP p ev a ->YxS p a) ->Yhy p ev cut ->scratchStart<=w2n cut ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YgM4 z ev.
Proof.
intros D start M Root Act Fr Pk Move(l&data&Low&Buf&Header&Slot&Data&Count&Size)High Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_).
assert(O88:YeP p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->YeP p ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact Slot|exists i;split;[exact I|reflexivity]]).
exists l,data;split;[lia|split;[exact Buf|split;[exact Header|]]].
set(P:=fun x:state 64 HostMemory.HostMemory=>Yl x ev 88=panSem.Word l/\ Yl x l 0=panSem.Word data/\Yl x l 16=panSem.Word(n2w 4)).
apply(YfEo p z P 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t Eq;unfold P,Yl;now rewrite(f_equal fst Eq:memory t=memory u).
- exact(conj Slot(conj Data Size)).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _(Us&Ud&Uc).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(YN _ _ Cp _ _ At)as Cu.
pose proof(eq_trans(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
destruct(Y5T f Wr)as[->|[->| ->]].
+assert(K:forall a,YeP p ev a ->memory t a=memory u a)by(intros a A;exact(Move a A site u args body ls rt At Here Enter r t Ex Fl)).
unfold P,Yl;rewrite(K _ O88),(K _(Ol 0 ltac:(cbn;auto))),(K _(Ol 16 ltac:(cbn;auto)));auto.
+pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
assert(K:forall i,i<=16 ->Yl t l i=Yl u l i).
{ intros i I.
assert(O:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:scratchStart<=w2n(l+n2w i)%w)by lia.
assert(Outside:w2n(l+n2w i)%w<w2n ev)by lia.
exact(YfGc input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr A(or_introl(or_introl Outside)) (@QlX.Y5R HostMemory.HostMemory _ A)Ex Fl). }
unfold P;rewrite !K by lia;split;[|auto].
unfold Yl;rewrite(YfH0 input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl);exact Us.
+pose proof(YsZ u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u(Yh guestFn_emit_transfer_log)en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(YjH(_,en)(YN _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
refine(YgM6 input ctxt s0 k en t ev _ cut l data D M Ren Fr EvU Low Buf Header Us Ud _ Uc High Ex).
change(Yl u l 8=panSem.Word(n2w 0));unfold Yl.
refine(eq_trans(YZn input ctxt s0 k p u site(l+n2w 8)%w 0 D Root(N.le_0_l _)_ At(ex_intro _ args Here))Count).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move _(Ol 8 ltac:(cbn;auto))q w args' b' ls' rt' At' Here' Enter' r' z' E' F').
Qed.
End QbX2.
Module QbX3.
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
Import QPQ QbX0 QbX2 QZ QT Qag Qa4 QgH QdX Qh6 Qcu Qil Qaa QbQ Qap QfB QaG QbP QaV QQ QwM Qac QjF QdI QbCI QbB0 QJ Qab Qaj QY QN QG QbB4 Qk1 QA9 QfP Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgMB input ctxt s0 k s t ev rec ret cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcG s ev rec -> (forall a,YeP s ev a ->scratchStart<=w2n a) -> (forall a,YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->forall a,YeP s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yhy s ev cut ->scratchStart<=w2n cut ->YgM4 t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YW9 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfHE s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yfq ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
destruct(YfHF input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) (fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yn z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yfq ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YeP z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(Yf9S z ev rec hp a(YfC z ev rec Pz)Fr Hpz Rlow A))).
assert(Fen:Yhy en ev cut).
{ unfold Yhy,Yl;rewrite Mem;exact Fresh. }
destruct(YgMA input ctxt s0 k en z rr ev rec cut D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Move en Site Entry a(or_introl(Oen a A)))Fen High B Flow)as(l&data&Lo&Buf&Header&Slot&Data&Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yl t l i=Yl z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yl;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QbX3.
Module QR0.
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
Import QCI QRG QZ QT QU QmZ QaO Qam MessageFields QfR Qax Qly QN Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Lemma YgMC {F} (s t:state 64 F)m parent gas bank sender recipient ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->YapJ s gas bank ->Ya s(strlit "caller")sender ->Ya s(strlit "current_target")recipient ->evaluate(YaeB,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\ Yl t m 16=panSem.Word sender/\ Yl t m 32=panSem.Word recipient.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis)Caller Current.
rewrite checked_message_program;intro E.
destruct(Sc(strlit "target")ltac:(cbn;auto))as(target&Target).
unfold YapA in E;cbn[write_fields]in E.
destruct(Yc4 _ _ _ _ _ _ E)as(s0&S0&E0).
destruct(Ybr _ _ _ _ S0)as(L0&_).
destruct(Yc4 _ _ _ _ _ _ E0)as(s1&S1&E1).
destruct(Ybr _ _ _ _ S1)as(L1&_).
destruct(Yc4 _ _ _ _ _ _ E1)as(s2&S2&E2).
destruct(local_store_frame s1 s2 m(strlit "caller")sender 16)as(L2&Send&_);try solve[unfold Ya;rewrite L1,L0;assumption];try exact S2.
destruct(Yc4 _ _ _ _ _ _ E2)as(s3&S3&E3).
destruct(local_store_frame s2 s3 m(strlit "target")target 24)as(L3&_&Keep3);try solve[unfold Ya;rewrite L2,L1,L0;assumption];try exact S3.
destruct(Yc4 _ _ _ _ _ _ E3)as(v&S4&T).
destruct(local_store_frame s3 v m(strlit "current_target")recipient 32)as(L4&Recv&Keep4);try solve[unfold Ya;rewrite L3,L2,L1,L0;assumption];try exact S4.
assert(Lv:locals v=locals s)by congruence.
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(Yc4 _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(Yc4 _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(Yc4 _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(YapI x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybr _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(YapE YapB _ _ _ _ _ My Sy YapG T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(YaeH z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);try solve[unfold Ya;rewrite L;assumption];try exact T4.
split;[reflexivity|split];unfold Yl;rewrite Ft,Fz,Fy,Fx,Fw;try frame_offsets.
1:rewrite Keep4,Keep3;[exact Send|frame_offsets|frame_offsets].
all:try exact Recv.
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Lemma YgMD {F}(s t:state 64 F)fp sp gas bank sender recipient ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapJ s gas bank ->Ya s(strlit "caller")sender ->Ya s(strlit "current_target")recipient ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\ Yl t m 16=panSem.Word sender/\ Yl t m 32=panSem.Word recipient.
Proof.
intros C Sp Fp Ordered Args Caller Current E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(Qly.YTk _ _ _ Read)as([parent] & ->).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YapK alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;apply(YgMC entry z m parent gas bank sender recipient ret M P(YapL s u parent m gas bank Args));try exact Fields.
all:unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End QR0.
Module QIw.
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
Import QR0 Qvh Qlt Qqz QZ QT QmC QJo QU Qaa QSd Qt9 QHd QaM QcZ MessageFields Qax Qtj Qbr Qq8 QiX QJ Qab Qa5 QN Qlk Qbb Qer Qos Qa7.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition transfer_arguments {F}(s t:state 64 F)m:Prop:=forall sender recipient,Ya s(strlit "caller")sender ->Ya s(strlit "to")recipient ->Yl t m 16=panSem.Word sender/\Yl t m 32=panSem.Word recipient.
Theorem YgME {F}(s t:state 64 F)vs ls rt fp sp gas bank m:code s=Yi ->extra.OPT_MMAP(eval s)YapR=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapJ(set_locals ls(dec_clock s))gas bank ->evaluate(Yh guestFn_child_message,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord m)),t) ->transfer_arguments s t m.
Proof.
intros C Args Look Sp Fp Ord Inputs Body sender recipient Caller To.
assert(Keys:Ya(set_locals ls(dec_clock s))(strlit "caller")sender/\ Ya(set_locals ls(dec_clock s))(strlit "current_target")recipient).
{ cbn[YapR List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
repeat split;reflexivity. }
destruct(YgMD(set_locals ls(dec_clock s))t fp sp gas bank sender recipient(ValWord m)C Sp Fp Ord Inputs(proj1 Keys) (proj2 Keys)Body)as(msg& [= <-] &Fields);exact Fields.
Qed.
Definition YgMF:=strlit "caller"::strlit "to"::YdDi.
Theorem YgMG {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s Qt9.child_msg_site v/\ evaluate(Qt9.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO YgMF s v/\globals v=globals s/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdDh;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem YgMH {F}(s t:state 64 F)ev rec tail empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymc s ->YiP site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YgMG s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qt9.child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YI3(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3x(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YPx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yl v ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Frame;intros i In Eq;apply Qa7.YdI in Eq; [cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YTT(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbH _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgME v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
intro Q;change(YiP endc m);eapply YdDr;[exact Cv|exact(YdDq s v Q(fun k I=>Slots k(or_intror(or_intror I))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QIw.
Module QbX4.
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
Import QbWz QbX1 QbX3 QbX0 QZ QT QmC Qag Qcu Qil Qmj Qco Qc8 Qaa QbQ Qap QbET QiK QfB QIw QaG Qah Q4N Quk QbP QF1 QQ QbER Qg5 Qqk QwM Qac Qbr QjF QdI QbCI Qq8 QiX QJ Qab Qaj QaS Qmi Qnk QjY Qlr QY QN QG Qwz Qlk QUA Qar Qtj QU Qae Qa4 Qby Qj1 Qbk Qxf QcS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgMI {F}(x y:state 64 F):Yx x=Yx y ->YJ3 x ->YJ3 y.
Proof.
intros Same;unfold YJ3,YF,YcF,YeY,Yl.
now rewrite(f_equal fst Same:memory x=memory y),(f_equal snd Same:globals x=globals y).
Qed.
Definition YgMJ(s en:state 64 HostMemory.HostMemory) (msg:word 64):Prop:=exists entry child cr a final out,reached Ybn s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ reached(Yh guestFn_frame_start)entry prologue en/\Yj en=Yj entry/\ YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ YcG entry child cr/\Yl entry child 112=panSem.Word msg/\~YiP entry msg/\ (YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w) /\ scratchStart<=w2n a/\YeK(w2n a)(globals en) /\~YxS en a/\ (exists hp,table_heap_frame s en hp hp) /\ FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\ (exists site,reached Ybn s Qtj.launch_tail site/\Ya site(strlit "cm")msg/\ transfer_arguments s site msg/\ forall off,off<=168 ->Yl en msg off=Yl site msg off).
Definition YgMK(s:state 64 HostMemory.HostMemory):Prop:=exists en msg,YgMJ s en msg.
Theorem YgML input ctxt s0 k s t ev rec tail:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail -> (Ymc s \/ ~YgMK s) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->~YJ3 t.
Proof.
intros D start Site Ev Ga Ar Geo MoveC Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mtop:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mtop Site)as Ms.
destruct(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YgMH s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Older&Qt&Args).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
destruct(YdDx Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Mtop Rsite)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Mtop Reach)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yrz en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f&top&_&T&Cl);rewrite Sp in T;injection T as<-;lia).
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YdAO Ybn s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&_&_&Keep&Body&Fin).
pose proof(reached_trans _ _ _ _ _ _ Site LocalStart)as Re.
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:empty_word opened)by(pose proof(Yuv _ _ _ _(strlit "evm_empty")Em Open)as(e&Ew);exists e;exact Ew).
destruct(Yf94 input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1&r1&R1&Cur1&_&Full1).
injection R1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(Full1 ltac:(destruct Fr as(_&Rf&_);lia))as Po.
destruct(YfRp input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2&r2&R2&Cur2&Wo).
injection R2 as<-;rewrite Cur in Cur2;injection Cur2 as<-.
destruct(YfS1 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(Ko:forall a,YeP opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo&_)]];[rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
assert(Emp:empty_word entry)by(unfold empty_word;rewrite Gentry;exact EmO).
assert(Ev':FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[unfold Yx;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
}
assert(Pkc:YcG entry child cr).
{ apply(YoF opened entry child cr Po(YCh opened entry Mo Men));[intros low Lw;unfold YaJ in*;rewrite Gentry;exact Lw|exact Ko].
}
assert(Wc:forall a,YeP entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n cr+104<=w2n a/\w2n a<w2n child)).
{ intros a A;exact(Wo a(YfHB opened entry child cr a Po Ko A)).
}
assert(Frc:Yhy entry child(cr+n2w 103)%w).
{ apply(YuF opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
}
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,YeP entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,YeP entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Off by lia;lia]. }
assert(QuietSound:YiP entry msg ->~YJ3 t).
{ intros Q.
intro Bad;refine(YgM9 input ctxt s0 k entry final child cr out(cr+n2w 103)%w msg D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Q Body Frc _(YgMI t final Final Bad)).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct MoveC as[Quiet|No].
{ apply QuietSound.
apply(YdDf site entry msg(w2n msg)Room(N.le_refl _)(YCh site entry Msite Men));[|exact(Qt Quiet)].
intros a Hi;rewrite(Above a ltac:(lia)),(Preserve Em a Hi),(f_equal fst Data:memory en=memory site);reflexivity. }
intro Loss.
assert(Busy:~YiP entry msg)by(intro Q;exact(QuietSound Q Loss)).
destruct(YbVf en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
assert(MoveC:forall p,reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->forall a,YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS p a).
{ intros p R0 SF a Own;apply NNPP;intro Miss;apply No.
assert(High2:w2n cr+104<=w2n a).
{ destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
assert(Order0:YeK(w2n a)(globals p)).
{ rewrite(f_equal globals SF:globals p=globals entry),Gentry;exists fp0,sp0;repeat split;try assumption;lia. }
exists p,msg,entry,child,cr,a,final,out.
assert(Scr:scratchStart<=w2n a)by lia.
assert(Gp:globals p=globals opened)by(rewrite(f_equal globals SF:globals p=globals entry);exact Gentry).
assert(Mp:mapped p)by exact(path_mapped _ _ _ _ Men R0).
assert(Saved:forall x,~YIJ cr x ->memory p x=memory opened x).
{ intros x Hx;rewrite(f_equal memory SF:memory p=memory entry),(Keep x Hx);exact(f_equal(fun m=>m x)(f_equal memory AF:memory ready=memory opened)). }
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"journal"]) ->FLOOKUP(globals p)key=FLOOKUP(globals s)key).
{ intros key In.
assert(Check:call_global_check key(preserves_key key 10)(Yh guestFn_frame_open)=true)by(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
rewrite Gp,(YbU key _(YbM key 10)_ Check en opened _(proj1 Me)Open),Gen.
destruct In as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Jr:FLOOKUP(globals p)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))by(apply Keys;cbn;auto).
repeat first[assumption|split].
- destruct(YXu en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Ko0&_).
exists hp;constructor.
+exact Hp.
+unfold Yn;rewrite Gp;exact Ho.
+exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
+exact(conj(N.le_refl _)Limit).
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+now rewrite(proj2 Mp),(proj2 Ms).
+exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ LocalStart R0)).
+intros x X;rewrite Saved.
*rewrite Ko0 by lia;rewrite(f_equal fst Data:memory en=memory site);apply Older;left;lia.
*intros(i&L& ->);rewrite Yq in X by lia;lia.
- exists site;split;[exact R|split;[exact Cm|split;[exact Args|]]].
intros i I;unfold Yl;rewrite(f_equal memory SF:memory p=memory entry).
rewrite Above by(rewrite Yq by lia;lia).
rewrite(Preserve Em)by(rewrite Yq by lia;lia).
now rewrite(f_equal fst Data:memory en=memory site). }
assert(Starter:YgM4 final child).
{ refine(YgMB input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body Frc _).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfS2 input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body)as(_&Ocf&_).
assert(ActF:YF final child).
{ unfold YF;rewrite<-Ev';exact(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YgM5 final child ActF Starter(fun a A=>ScrE a(Ocf a A)) (YgMI t final Final Loss)).
Qed.
Theorem YgMM input ctxt s0 k s t ev rec tail:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail -> (Ymc s \/ (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a)) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->~YJ3 t.
Proof.
intros D start Site Ev Ga Ar Geo Move Run.
refine(YgML input ctxt s0 k s t ev rec tail D Site Ev Ga Ar Geo _ Run).
destruct Move as[Q|Move];[now left|right].
intros(en&msg&entry&child&cr&a&final&out&Path&_&R&SF&Act&_&_&_&_&_&_&_&Own&_&_&Miss&_).
exact(Miss(Move entry en child a(reached_trans _ _ _ _ _ _ Site Path)R SF Act Own)).
Qed.
End QbX4.
Module QbX5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGJ QbX4 QZ QT QaF Qap QaG QbF Qbc Qai QjF QdI Qdm QJ Qab QY QN QG Qlk QIw QU QmG Qc5 Qby Qtt.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YgMN(s:S):Prop:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybu s bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ Ya s(strlit "caller")sender/\Ya s(strlit "to")recipient/\ Ycv bs sender/\Ycv bs recipient.
Definition YgMO(s:S):Prop:=exists en msg,YgMJ s en msg/\ ~Yfz6 en msg/\~Yfua en/\ ~YgMN s.
Lemma YgMP(s en site:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yl en msg off=Yl site msg off) ->transfer_arguments s site msg -> ~Yfz6 en msg ->~YgMN s.
Proof.
intros Frame J Cells Args Miss(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient& (R&Ix&Fld&Links) &Log&From&To&A&B).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(Yq1 s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
destruct(Args sender recipient From To)as(Send&Recv).
rewrite J,Cells,Cells by lia;auto.
Qed.
Theorem YgMQ input ctxt s0 k lower d u s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d Ybn s ->YgMK s ->YgMO s.
Proof.
intros D start U P Site Run Time R(en&msg&Context0).
pose proof Context0 as(entry&child&cr&a&final&out&Path&Ret&Local&Frame&Act&Cur&Fr&Lo&Gap&Full&At&Busy&Own&High&Order&Miss& (hp&Heap) &Jr&site&Here&Cm&Args&Cells).
pose proof(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Path Local))as Nested.
pose proof(reached_trans _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
exists en,msg;split;[exact Context0|].
assert(N:~Yfz6 en msg).
{ intro Rows;apply Miss.
assert(Ev:YF en child)by(unfold YF;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yl en child 112=Word msg)by(unfold Yl;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
exact(Yfz7 input ctxt s0 k lower en res fin child msg D U P Pro Whole Cut Ev Fr Ptr Rows a High Order). }
split;[exact N|split].
- intro Tables;apply Miss;apply(YfBN input ctxt s0 k en a D Pro High).
exact(Yfub input ctxt s0 k en res fin a lower D U P Pro Whole Cut High Order Tables).
- exact(YgMP s en site msg hp Heap Jr Cells Args N).
Qed.
End QbX5.
Module QbX6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX5 Q3c Quw QZ QU QmG Qbc QJ Qaj QN Qc5 Qlk Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Definition YgMR(pre u:S):Prop:=exists bs pl rows n bo arr tx log builder anchor fence first,Ybu pre bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ (forall to,Ya u(strlit "to")to ->Ycv bs to) /\ (exists pm,Ya u(strlit "msg")pm/\ forall sender,Yl pre pm 32=panSem.Word sender ->Ycv bs sender).
Lemma YgMS body target(h pre u en:S):evaluate(body,h)=(None,pre) ->reached target h Ybn en ->Yx pre=Yx u ->Yx en=Yx pre ->YFe u en ->YgMR pre u ->YgMN en.
Proof.
intros Prefix Reach Data Same(sender&recipient&From&To&LocalTo&Case) (bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&Tables&Log&ToOk&pm&Pm&FromOk).
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
- refine(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbH _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
refine(conj Log(conj From(conj To(conj _(ToOk recipient LocalTo))))).
destruct Case as[->|Field];[exact(ToOk recipient LocalTo)|apply FromOk].
unfold Yl;rewrite(f_equal fst Data:memory pre=memory u);exact(Field pm Pm).
Qed.
End QbX6.
Module QbX7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbOm QbX6 QbOl QzG QZ QT QU Qaa Qap QaG QmG QaM QQ Qbc QN Qc5 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition current_key(h pre:S)ev bs:Prop:=exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\Yl pre pm 32=panSem.Word addr/\ Ycv bs addr.
Definition YgMT(h pre:S)ev:Prop:=exists bs pl rows n bo arr tx log builder anchor fence first,Ybu pre bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\current_key h pre ev bs.
Lemma YgMU ev bs:YH ev ->Ycv bs(ev+n2w 240)%w.
Proof.
intros(L&H&_);right;change(w2n Yy)with scratchStart.
change(w2n ev+280<=2965299200)in H.
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YgMV(h pre u:S)ev f tgt: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YH ev ->YF h ev ->caller_path Yb8 tgt u(Yh f)h ->YgMT h pre ev ->YgMR pre u.
Proof.
intros Kind M Fr Ev Path(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&Tables&J&pm&addr&Ptr&Safe&Old&New&Key).
assert(A:Yfz4 h u ev).
{ destruct Kind as[->| ->].
- exact(Yfz5 h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(Yfz5 h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p&to&P&Msg&To&Cases).
rewrite Ptr in P;injection P as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first.
refine(conj Tables(conj J(conj _(ex_intro _ pm(conj Msg _))))).
- intros w W;unfold Ya in W,To;rewrite To in W;injection W as<-.
destruct Cases as[->|Field];[exact(YgMU ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as<-.
- intros w W;rewrite New in W;now injection W as<-.
Qed.
End QbX7.
Module QO0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD QqS QrV Qas QwK Qi9 Qap QbD QAb QaV Qj6 QQ QeU Qhq QP9 Qaq QJ QN Qdu QG Qae QdB Qak Qa0 Qar Qoa QZ Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Section PaidTables.
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Ylc {F}(x:state 64 F):Prop:=Yff x bs pl rows n bo arr tx log builder msg fence first/\ Yb7 x tx/\YgC x tx.
Lemma Yze {F}(x t:state 64 F):Ylc x -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->memaddrs t=memaddrs x ->be t=be x -> (forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->Ylc t.
Proof.
intros(Ix&Order&St&Cr)Keys Dom Byte Keep.
split;[exact(YVZ x t _ _ _ _ _ _ _ _ _ _ _ _ Ix Keys Dom Byte Keep)|].
pose proof(proj1(proj1 Ix))as R.
pose proof R as(hp&_&_&_&H&_&Hi&BT&_).
assert(P:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(YV2 x t bs pl rows n bo arr tx log builder msg fence first hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a ltac:(lia)))as(Cells&Transfer).
split.
- apply(Yic x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.
Lemma Y8m(start x t:state 64 HostMemory.HostMemory)ev rec site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Y3b x ev rec ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Ylc x ->Yl t msg 32=Yl x msg 32/\Yp3 x t ev/\Ylc t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Tables.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
{ pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_).
unfold Yl;apply Low;refine(N.le_trans _ _ _ _ Hi);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ intros a A;apply Hz;[lia|apply YdE0|apply YdE0];lia. }
apply(Yze x t Tables K Dom Be).
intros q End;exact(Low q End).
Qed.
End PaidTables.
End QO0.
Module Qlu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qjr QaD Qas Q9Y QU Qb1 Qan QtJ Qnz Qai QJ QaJ QaR QN Qkc QG QzD QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yfz {F}(s t:state 64 F)bs tx msg fence first:Prop:=forall owns,Y7 s bs tx msg fence first owns ->exists more,Y7 t bs tx msg fence first more/\ forall b len,owns b len ->more b len.
Lemma Yrd {F}(s u t:state 64 F)bs tx msg fence first:Yfz s u bs tx msg fence first ->Yfz u t bs tx msg fence first ->Yfz s t bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(mid&M&L);destruct(B mid M)as(more&T&H).
exists more;split;[exact T|intros b len I;exact(H b len(L b len I))].
Qed.
Theorem YgMW input ctxt initial k en z ret lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YaE en ev rec ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->Yfz en z bs tx msg fence first/\ forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At U P Run Low Stack RM Sponge key Kp Kb Ka.
split.
2:{ destruct(Yft en ev rec Stack)as(sp&Sp&Lo&Hi).
intros a A;exact(Y7G input ctxt initial k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low). }
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
End Qlu.
Module QbX8.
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
Import QkZ QaD QaB QiD Qlu QbIM QbOC Qas QZ QT Q9Y QU QCk Qco Qaa Qap QaG QQ Qbu QYW Qbr Qab Qbv Qbj QkB QaR QN Qat Qc9 Qjf Qae QcU Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YgMX {F}(s t:state 64 F)ev r hp addr ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(YhE fin t bs tx msg fence first owns(eq_trans EndFrame Inner)).
exact(proj1(Yfx8 en fin bs tx msg fence first r hp addr(n2w 1)rv owns BsR TxR MsgR Men(YhE s en bs tx msg fence first owns eq_refl Init) (or_introl S152) (Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall)).
Qed.
Lemma YgMY {F}(s t:state 64 F)ev r hp addr c ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(YhE u t bs tx msg fence first owns EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(YhE fin u bs tx msg fence first owns Inner).
exact(YgMX en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(YhE s en bs tx msg fence first owns eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma YgMZ {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->Yfz s t bs tx msg fence first.
Proof.
intros M(N&Ix&LF&LH)Addr C E owns Rt.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(YhE z t bs tx msg fence first O Ft).
exact(YgMY en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(YhE s en bs tx msg fence first O eq_refl RO)).
Qed.
End QbX8.
Module Q7y.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD Qlu QXh QbIR QMm QbIM QbX8 Qas Qgu QT QU Qkq QoG Qaw Qan Qaa Qap Qc0 Qah QrX Qf8 QaV Qbo QtB QdE QQ QbF Qba Qbu Qfx Qx7 QYW Qac Qai Qct QJ Qec Qab QY QN Qkc QG QMy Qae Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YvD {F}(h x y:state 64 F)bs tx msg fence first:Yj y=Yj x ->Yfz h x bs tx msg fence first ->Yfz h y bs tx msg fence first.
Proof.
intros Eq H;refine(Yrd h x y _ _ _ _ _ H _).
intros owns G;exists owns;split;[exact(YhE x y _ _ _ _ _ _ Eq G)|auto].
Qed.
Lemma YXI {F}(h x y:state 64 F)bs tx msg fence first:YlR x y ->Yfz h x bs tx msg fence first ->Yfz h y bs tx msg fence first.
Proof.
intros(G&D&B&W)H;refine(Yrd h x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp&_&_&_&P&A&Max&_).
refine(YuI x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yn;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
Lemma YgMa {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->Yfz h s bs tx msg fence first ->Yfz h t bs tx msg fence first.
Proof.
intros Static M Fr St Run Flow H0;refine(Yrd h s t _ _ _ _ _ H0 _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp&_&_&_&H&A&Max&_).
destruct(Yt0 stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YuI s t bs tx msg fence first owns hp hp R _).
constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem YgMb input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=fun x=>Yfz h x bs tx msg fence first in(ext=true ->forall en z v aa ak,reached main sys(YCV ext)en ->YZ en ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya9 z ev rec/\Rows z) ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code.
assert(Init:Rows h)by(intros owns R;exists owns;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(YXI h h t bs tx msg fence first Done Init)|apply(YvD h l1 t bs tx msg fence first F1)].
pose proof(YXI h h u1 bs tx msg fence first Keep1 Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(YvD h l2 l1 bs tx msg fence first F2).
pose proof(YXI h u1 u2 bs tx msg fence first Keep2 Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(YXI h u2 l2 bs tx msg fence first Done Rows2)|apply(YvD h l3 l2 bs tx msg fence first F3)].
pose proof(YXI h u2 u3 bs tx msg fence first Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YgMa chg h u3 l3 ev rec 2 _ bs tx msg fence first Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(YgMa chg h u3 u4 ev rec 2 _ bs tx msg fence first Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgMZ u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(Yrd h u4 u5 _ _ _ _ _ Rows4 Warm)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YvD h last l3 bs tx msg fence first Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCV ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YvD h u5 en bs tx msg fence first eq_refl Rows5).
assert(HZ:Ya9 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(Yrd h en z _ _ _ _ _ RowsE _).
exact(proj1(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien)) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YgMa T h u6 last ev rec 3 r bs tx msg fence first Ct(path_mapped _ _ _ _ Ms Next)Fr(YiU z u6 ev rec eq_refl(proj1 HZ))Tail Lf(YvD h z u6 bs tx msg fence first eq_refl(proj2 HZ))).
Qed.
End Q7y.
Module QCm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD Qlu Q7y QM7 Qgu QZ Qi9 Qaa Qap QbD QAb Qfp Qbo QQ Qbu Qfx Qhq Qx7 QJ Qab Qaj QN Qdu QG Qkh Qae Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition Ylt {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=Yfz h x bs tx msg fence first/\cellP x ev rec addr(memory h addr).
Definition Ye0(ev rec addr:word 64):=Yna ev rec addr/\YO2 ev addr/\w2n rec<=w2n addr/\ addr<>(ev+n2w 32)%w/\addr<>(ev+n2w 40)%w.
Lemma watch_frame {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:Yj y=Yj x ->Ylt h x bs tx msg fence first ev rec addr ->Ylt h y bs tx msg fence first ev rec addr.
Proof.
intros E(R&C);exact(conj(YvD h x y _ _ _ _ _ E R) (cellP_data x y ev rec addr _(f_equal(@Yx _)E)C)).
Qed.
Lemma watch_stack {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first addr:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec addr ->evaluate(stmt,s)=(r,t) ->YaX r ->Ylt h s bs tx msg fence first ev rec addr ->Ylt h t bs tx msg fence first ev rec addr.
Proof.
intros Static M Fr Gap(Cls&_)Run Flow(R&Cell).
exact(conj(YgMa stmt h s t ev rec fuel r _ _ _ _ _ Static M Fr(proj1(proj1 Cell))Run Flow R) (Y56 stmt s t ev rec fuel r addr _ Static M Fr Gap Cls Cell Run Flow)).
Qed.
Lemma YgMc {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ye0 ev rec addr ->Ylt o x bs tx msg fence first ev rec addr ->Ylt o t bs tx msg fence first ev rec addr.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros(_&_&Rx&N32&N40) (R&_&Bank&Cell).
split.
- refine(Yrd o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(YuI x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yl t ev i=Yl x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
End QCm.
Module QHf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbNd Qfa QYN Qju QMm QFa Qgu Qvo Qap QaE Qbo QQ Qfx Qct Qab QN.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Inductive refund_path:S->S->Prop:= |refund_memory:forall x y,YlR x y ->refund_path x y|refund_stack:forall stmt x y ev rec fuel r,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->YH ev ->Ya9 x ev rec ->evaluate(stmt,x)=(r,y) ->YaX r ->refund_path x y|refund_scratch:forall stmt x y r,evaluate(stmt,x)=(r,y) -> (forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->refund_path x y|refund_trans:forall x y z,refund_path x y ->refund_path y z ->refund_path x z.
Lemma YEd(s t:S):Yj t=Yj s ->refund_path s t.
Proof.
intros E;apply refund_memory;split;[exact(f_equal globals E)|split;[exact(f_equal memaddrs E)|split;[exact(f_equal be E)|]]].
intros;rewrite(f_equal memory E:memory t=memory s);reflexivity.
Qed.
Lemma YJs(s t:S)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->refund_path s t ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Path;induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(YzW x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Op).
- exact(Yfex stmt x y ev rec fuel r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check M Fr St Run Flow Before After).
- intro R;refine(Yfvp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After x y stmt r R Run _ _ Low);intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
- intro R;exact(J(IH R)).
Qed.
Lemma YJr(s t:S)ws item kb bs pl rows n bo arr tx log builder msg fence first:refund_path s t ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intro Path;induction Path as[x y(G&D&B&W)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- apply(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption;intros;now rewrite G.
- exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel r Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x y _(Keys(strlit "ws")ltac:(discriminate))D B Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
- intro R;exact(J(IH R)).
Qed.
End Transport.
End QHf.
Module QL7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qg0 Q7y QCm QMm QHf QZ QT QdX Qaa Qap QaO QaK Qcf Qbo Qql QQ QN Qoa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition Ypn {F}(x z:state 64 F)ev:=YlR x z/\ (forall i,i=168 \/i=176 ->Yl z ev i=Yl x ev i) /\ Yp3 x z ev.
Section Setup.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Lemma YgMd(s t:state 64 F):globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall x,(w2n x<w2n ev \/w2n ev+280<=w2n x \/exists j,List.In j[8;16;24;32;40;88;136;168;176;232] /\x=(ev+n2w j)%w) ->memory t x=memory s x) ->memory t a=memory s a ->Watch s ->Watch t/\Ypn s t ev.
Proof.
intros G D B K Word(Reg&Stack&Bank&Old).
assert(L:YlR s t).
{ refine(conj G(conj D(conj B _)));intros x Low;apply K;left;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
split.
2:{ split;[exact L|split].
- intros i I;apply K;right;right;exists i;split;[cbn;intuition congruence|reflexivity].
- intros addr Hi;apply K;right;now left. }
split;[exact(YXI o s t _ _ _ _ _ L Reg)|split].
- exact(proj1(Yfxf s t s ev rec Fr Gap G ltac:(intros q[A|[A|(j&In& ->)]];apply K;[now left|right;now left|right;right;exists j;split;[cbn in In|-*;tauto|reflexivity]]) (conj Stack(fun _ _=>eq_refl)))).
- split;[|exact(eq_trans Word Old)].
intros b c L8 L232;unfold Yl in L8,L232.
rewrite K in L8 by(right;right;exists 8;cbn;auto).
rewrite K in L232 by(right;right;exists 232;split;[cbn;tauto|reflexivity]).
exact(Bank b c L8 L232).
Qed.
Lemma setup_store(x z:state 64 F)dst val r:YwN[72;184]dst val=true ->Watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Watch z/\Ypn x z ev.
Proof.
intros Sq Ix Run Flow.
pose proof(proj1(proj1(proj1(proj2 Ix))))as Ev.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgMd x z(proj2(Ybr _ _ _ _ Run))D B _ _ Ix).
2:{ apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));apply(proj1 Hand);cbn in In|-*;tauto. }
intros addr Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Lemma YgMe(x z:state 64 F)v:mapped x ->Watch x ->evaluate(Yh guestFn_to_address_masked,x)=(Some(panSem.Return v),z) ->Watch z/\Ypn x z ev.
Proof.
intros M Ix Run.
pose proof(proj1(proj1(proj1(proj2 Ix))))as Ev.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy x z ev v(proj1 M)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(G&Mem).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgMd x z G D B _ _ Ix).
- intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- apply Mem;left;exact(proj2(proj1(proj2 Clear))).
Qed.
End Setup.
End QL7.
Module QbX9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoa QbX7 QO0 QL7 QZ Qaa Qap QmG Qbc Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YmS(s t:S)ev msg:Prop:=Yl t msg 32=Yl s msg 32/\Yp3 s t ev.
Lemma YrG(s x t:S)ev msg:YmS s x ev msg ->YmS x t ev msg ->YmS s t ev msg.
Proof.
intros(A&B)(C&D);split;[exact(eq_trans C A)|].
intros a High;exact(eq_trans(D a High)(B a High)).
Qed.
Lemma YTF(x t:S)ev bs pl rows n bo arr tx log buf msg fence first:Ylc bs pl rows n bo arr tx log buf msg fence first x ->Ypn x t ev ->YmS x t ev msg.
Proof.
intros Tables((_&_&_&Low) &_&Upper);split;[|exact Upper].
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_).
unfold Yl;apply Low;refine(N.le_trans _ _ _ _ Hi).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Definition Yz8(s:S)ev msg bs:Prop:=exists pm addr,Yl s ev 112=panSem.Word pm/\Yl s pm 32=panSem.Word addr/\ Ycv bs addr/\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
Lemma YgMf(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:YH ev ->Yj h=Yj s ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->Yz8 s ev msg bs ->YmS s pre ev msg ->current_key h pre ev bs.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)(Low&High).
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:Yl pre pm 32=Yl s pm 32).
{ destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yl in*;rewrite(f_equal memory E:memory h=memory s),Cell.
refine(conj Ptr(conj _(conj Field(conj Field Key)))).
destruct Loc as[->|Top].
- pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdE0;lia|right;lia].
Qed.
End QbX9.
Module QbXA.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qap QZ Qba Qan Qct QeU Qa2.
Open Scope N_scope.
Definition YgMg {F}(s:state 64 F)(bs:word 64):=exists ev rec current target pl rows n bo arr tx log builder fence tab,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ w2n current+40<=scratchStart/\Yl s ev 112=Word current/\Yl s current 32=Word target/\ 88<=w2n target/\w2n target+20<=w2n bs/\Yaj bs tx/\w2n YG<=w2n bs/\ (Ya9 s ev rec/\ Yff s bs pl rows n bo arr tx log builder current fence tab) /\Ybw s ev 16=0.
End QbXA.
Module QbXB.
Import alignment.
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
Import QhI QbY Qab Qat QfS Qa9 QbE Qsd Qau QadB Qby Qbh Qfu.
Lemma YgMh {F}(s t:state 64 F)hp stop msg other:YdB6 s hp msg other ->w2n msg+176<=w2n hp ->table_heap_frame s t hp stop ->YdB6 t stop msg other.
Proof.
intros(a&b&Rows&A&B&owns&G&Unique)Room[H E Al Span BG TG Dom Byte Keep].
assert(Same:forall r base len addr,List.In r(other++[a;b]) ->YV r base len ->YD base len addr ->memory t addr=memory s addr).
{ intros r base len addr I Seg[Lo End].
destruct(proj1(proj1 G r I))as(Base&Width&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Limit);apply Keep;lia. }
assert(L:forall r,List.In r(other++[a;b]) ->YEv s r ->YEv t r).
{ intros r I Link;apply(proj2(Yfc s t hp r(conj(proj1(proj1 G r I))Link)Dom Byte(fun base len addr=>Same r base len addr I))). }
exists a,b;split.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[Lo End];apply Keep;lia]|exact Rows].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- split;[apply L;[apply in_or_app;right;cbn;auto|exact A]|split;[apply L;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[exact(YlZ s t hp stop _ _ G(proj1 Span)Dom Byte Same)|exact Unique].
Qed.
End QbXB.
Module QbXC.
Import QaD Qby Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qan QbY Qab Qaz QgT Qat QfS Qa9.
Import alignment.
Import QbO Qcx QbX QtT QtV Qd7 Qba QeU Qb4Q.
Theorem YgMi input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->YsL sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yl wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Ydg wrapper bs pl rows n bo arr tx log builder msg fence first/\Yff wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YepT input ctxt s0 k sys fin lower bs pl rows n bo arr ret). Qed.
End QbXC.
Module QbXD.
Import QaD QFb Qby Qaz QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qan QbY Qab Qaz QgT Qat QfS Qa9.
Import alignment.
Import QbO Qcx QbX QtT QtV Qd7 Qba Qb6j QadB QaJ Qbv QbXC QeU.
Theorem YgMj input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->YsL sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yl wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Ydg wrapper bs pl rows n bo arr tx log builder msg fence first/\Yff wrapper bs pl rows n bo arr tx log builder msg fence first/\exists hp other,Yn wrapper hp/\YdB6 wrapper hp msg other.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YgMi input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&Word&To&W&Wrap&Exit&Time&Name&Ord&Gr&fence&first&Tables&Ix).
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcyA input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(a&b&hp&P1&P2&_&_&_&Cold&Storage).
pose proof(proj1 Storage)as Heap.
assert(R:exists other,YdB6 wrapper hp msg other).
{ apply(YewJ wrapper bs pl rows n bo arr tx log builder msg fence first hp(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Heap).
- destruct P1 as(_&A);unfold Yl in A;unfold load_table;rewrite A.
destruct Cold as(keys&nodes&order&half&Layout&Head&Root&Rest);exact Root.
- destruct P2 as(_&A);unfold Yl in A;unfold load_table;rewrite A.
destruct Storage as(_&_&_&keys&nodes&order&half&Layout&Head&Root&Rest);exact Root. }
destruct R as(other&R);exists wrapper,last,msg,tx,log,builder,target;repeat first[assumption|split|exists fence,first|exists hp,other].
Qed.
End QbXD.
Module QbXE.
Import QaD Qby Qaa.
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
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcx QbX QeU Qajt QaJ Qbv QDF Qb4G.
Lemma YgMk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ya6 s bs pl rows n bo arr tx log builder ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yff s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros G M((_&Cache&Idx) &Order)Frame.
pose proof(YEs s t bs pl rows n bo arr tx log builder msg fence first hp stop M Frame)as Mt.
pose proof(YRW s t bs pl rows n bo arr tx log builder msg fence first hp stop M Frame)as Room.
destruct Frame as[H P Al Span Bg Tg D B Old].
split;[split;[exact(YcyG t bs pl rows n bo arr tx log builder msg fence first Mt)|exact(YepF s t bs pl rows n bo arr tx log builder hp stop G H P(proj1 Span)Cache Idx D B(fun a _=>Old a))]|].
assert(Slots:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Low;unfold load_table;rewrite Old;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End QbXE.
Module QbXF.
Import QDF QaD Qby Qbg QaH QcZ Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc Qgi QbU QbB QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac QhI Qan QaI QaB QbY Qab Qaz QgT Qat QfS Qa9.
Import alignment.
Import QbO Qcx Qic QbX QtT QtV Qof QLa Q73 QBu QbU Qqs QbB Qgi Qba QDF QadB QbXB QadI QnJ QbXD QbXE QeU Qf8.
Theorem YgMl input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->YsL sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te before returned out tx log builder target,Ya sys(strlit "target")target/\memory en target=memory sys target/\Yl en msg 104=Word target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\YhR en msg te/\ (Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 en bs pl rows n bo arr tx log builder/\(exists fence first,Ydg en bs pl rows n bo arr tx log builder msg fence first/\Yff en bs pl rows n bo arr tx log builder msg fence first/\exists hp other,Yn en hp/\YdB6 en hp msg other/\YbF en msg) /\YgJ en msg bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ exists entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ reached Ybk entry Ycq en/\evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YgMj input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&OperandEq&To&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm&Ix&heap0&other&Heap0&Access).
pose proof(Yas _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YKb start wrapper msg lower M(Yaa _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd2J input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:YhR wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd6h input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
destruct Inputs as(actual&Lower&UpperT&Cell24&Cell32&Cell104&Cell136&ZeroTail).
rewrite To in Cell24;injection Cell24 as<-.
assert(Inputs:YgJ wrapper msg bs)by(exists target;auto 8).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya6 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd6f entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(Ientry:Yff entry bs pl rows n bo arr tx log builder msg fence first)by(destruct Ix as(Iw&Hw);split;[exact(YiX wrapper entry bs pl rows n bo arr tx log builder msg fence first Iw eq_refl eq_refl eq_refl)|exact Hw]).
pose proof(YgMk entry en bs pl rows n bo arr tx log builder msg fence first h stop G0 Warm Ientry Prefix)as Ien.
assert(WarmE:Ydg en bs pl rows n bo arr tx log builder msg fence first)by(exact(YEs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YgJ en msg bs)by(exact(Y4C entry en msg bs h stop Inputs Prefix(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Room:w2n msg+176<=w2n h)by(exact(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(H0s:Yn entry h)by(destruct Prefix as[H0 _ _ _ _ _ _ _ _];exact H0).
assert(Gentry:YdB6 entry h msg other).
{ unfold Yn in Heap0,H0s;change(FLOOKUP(globals wrapper)(strlit "heap_ptr")=Some(ValWord h))in H0s;rewrite H0s in Heap0;injection Heap0 as<-.
exact(YdBa wrapper entry _ _ _ eq_refl Access). }
pose proof(YgMh entry en h stop msg other Gentry Room Prefix)as AccessEn.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap&o&f&Heap&_&_&BFit&TFit&_);unfold Yn in H0,Heap;rewrite H0 in Heap;injection Heap as<-.
pose proof(YewK input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as Order0.
assert(OrderEn:YbF en msg)by(apply(Ysb entry en msg ltac:(pose proof(w2n_lt h);lia));[intros addr[Lw Hw];apply Keep;lia|exact Order0]).
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:Yl en msg 104=Word target).
{ unfold Yl;rewrite Keep;[exact Cell104|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;split;[exact WarmE|split;[exact Ien|];exists stop,other;exact(conj H1(conj AccessEn OrderEn))]|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End QbXF.
Module QbXG.
Import QDF Qby QaD Qez QaH Qaz QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QbU QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI Qan QbY Qab Qaz QgT Qat QfS Qa9.
Import alignment.
Import QbO Qcx QbX QtT QtV Qof QbU QfF Qgk Qba Qm6 QadB QbXB QIZ QbAS QjU Qbv Qjj QnJ Qb2 QbXF QbXE QeU.
Theorem YgMm input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->YsL sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists after last frame msg te before returned out tx log builder target,Ya sys(strlit "target")target/\memory after target=memory sys target/\Yl after msg 104=panSem.Word target/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\(Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 after bs pl rows n bo arr tx log builder/\(exists fence first,Ydg after bs pl rows n bo arr tx log builder msg fence first/\Yff after bs pl rows n bo arr tx log builder msg fence first/\exists hp other,Yn after hp/\YdB6 after hp msg other/\Ybi after frame msg/\(exists a b,YfF after hp frame a b/\w2n bs<=w2n(Yo a) /\w2n bs<=w2n(Yo b)) /\YTv after frame 168 264/\YTv after frame 176 272) /\(YgJ after msg bs/\YdH after frame msg) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\Ya before(strlit "out")out/\Yj before=Yj returned.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YgMl input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&target&Target&Operand&Code&Low&High&Site&Body&Name&Empty&Order&G& (fence&first&Warm&Ix&h0&other&H0&Access&OrderEn) &Inputs&I&Out&Frame&_).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(YaP _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(YdDe input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn(reached_trans _ _ _ _ _ _ At Site)Name Empty G Body ltac:(lia))as(after&last&Tail&Exec&Ch&Layout&Packet&Link&Env&Active&h&Prefix&Handle).
pose proof(YgMk en after bs pl rows n bo arr tx log builder msg fence first h h G Warm Ix Prefix)as Ia.
pose proof(YEs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as WarmA.
pose proof(Y4C en after msg bs h h Inputs Prefix(YRW en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix))as ArgsA.
assert(Room:w2n msg+176<=w2n h)by(exact(YRW en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
assert(Eh:h0=h)by(destruct Prefix as[H _ _ _ _ _ _ _ _];unfold Yn in H,H0;rewrite H in H0;injection H0 as E;exact(eq_sym E)).
subst h0;pose proof(YgMh en after h h msg other Access Room Prefix)as Aafter.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
pose proof G as(heap&o&f&Heap&_&_&BsFit&TxFit&_);unfold Yn in Hp,Heap;rewrite Hp in Heap;injection Heap as<-.
destruct(Handle fence first Warm)as(WarmHandle&Storage&SavedA&SavedB).
assert(Account:load_table(memory after)frame 168=load_table(memory after)msg 152).
{ destruct WarmHandle as(tab&Ev&ChA&MsA);unfold Yl in ChA,MsA;unfold load_table;rewrite ChA,MsA;reflexivity. }
pose proof(Yf6q after h msg frame other Aafter(proj1 Layout)(proj2 Span)Account Storage)as(acc&stor&RowsPair).
assert(OrdA:YbF after msg)by(apply(Ysb en after msg ltac:(pose proof(w2n_lt h);lia));[intros addr[Lw Hw];apply Keep;lia|exact OrderEn]).
assert(Both:exists a b,YfF after h frame a b/\w2n bs<=w2n(Yo a) /\w2n bs<=w2n(Yo b)).
{ exists acc,stor;split;[exact RowsPair|];pose proof RowsPair as(Pa&Pb&_);rewrite Pa,Pb,Account,Storage;destruct WarmA as(_&_&_&_&_&_&_&BF&TF&MF&_);unfold YbF in OrdA;lia. }
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));exact Operand|split;[unfold Yl;rewrite Keep;[exact Code|rewrite Yq;pose proof(w2n_lt h);lia]|]]];exact(conj(reached_trans _ _ _ _ _ _ Site Tail)(conj Exec(conj Ch(conj Layout(conj Packet(conj Link(conj Env(conj Order(conj Active(conj(ex_intro _ fence(ex_intro _ first(conj WarmA(conj Ia(ex_intro _ h(ex_intro _ other(conj Hp1(conj Aafter(conj(conj Account Storage)(conj Both(conj SavedA SavedB)))))))))))(conj(conj ArgsA WarmHandle)(conj I(conj Out Frame))))))))))))).
Qed.
End QbXG.
Module QbXH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjj Qcx QaD Qb8 QDF QjU Qb2 QZ QT Qm6 QU Q8s QcM Q2o Qgg Qan QbXG Qcd QadB QaH Qba Qgk Qof QeU Qai QbO Qaf QJ Qab QaS QalE QfF QY QN Qat QG Qge Qaz QbU Qez Qae QkP QYM QfU QiH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QgT QgC.
Theorem YgMn input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->lower<=clock first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs/\YE9 first bo arr(n2w 0) /\forall fin ret,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists after last frame msg te before returned out tx log builder target,Yl after frame 64=panSem.Word(n2w 30000000) /\(exists rc fee,(fee=0 \/fee=100 \/fee=3000) /\forall post,reached(Yh guestFn_process_unchecked_system_transaction)first prepared post ->Yre post frame rc/\spendable post frame+fee=30000000) /\Ya first(strlit "target")target/\Yl after msg 104=panSem.Word target/\ (forall q probe,reached QG.entry_call start q probe ->memory probe target=memory after target ->YUm probe target) /\ reached(Yh guestFn_process_unchecked_system_transaction)first YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\(Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 after bs pl rows n bo arr tx log builder/\(exists fence first_tab,Ydg after bs pl rows n bo arr tx log builder msg fence first_tab/\Yff after bs pl rows n bo arr tx log builder msg fence first_tab/\exists hp other,Yn after hp/\YdB6 after hp msg other/\Ybi after frame msg/\(exists a b,YfF after hp frame a b/\w2n bs<=w2n(Yo a) /\w2n bs<=w2n(Yo b)) /\YTv after frame 168 264/\YTv after frame 176 272) /\(YgJ after msg bs/\YdH after frame msg) /\ reached(Yh guestFn_process_unchecked_system_transaction)first Yec before/\Ya before(strlit "out")out/\Yj before=Yj returned.
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(Ycxw input ctxt s0 k first lower D Root Cut U P)as(b0&f0&hdr&bo&arr&pl&rows&n&bs&At0&_&Frame0&_&J0&Input&KeyEnd&Head&I0&B0).
assert(b0=b)by exact(YeT start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yj first=Yj f0)by congruence.
assert(Journal:YE9 first bo arr(n2w 0)).
{ change(YE9(Yj first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:YsL first bs).
{ change(YsL(Yj first)bs);rewrite F;exact I0. }
assert(Builder:YVT first(w2n arr+128)).
{ change(YVT(Yj first)(w2n arr+128));rewrite F;exact B0. }
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(Ycy5 b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
assert(HeapFloor:YaJ(w2n(YE bs)+64)(globals first)).
{ destruct Journal as(hp&key&log&b0&tab&_&_&_&_&_&_&_&Gap& (_&_& (h&Ptr&Fit) &_) &_);exists h;split;[exact Ptr|lia]. }
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret Run Time.
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
destruct(YgMm input ctxt s0 k first fin lower bs pl rows n bo arr ret D(reached_trans _ _ _ _ _ _ At First)U P ltac:(lia)Run ltac:(lia)B Group Initial HeapFloor Floor KeyLo)as(after&last&frame&msg&te&before&returned&out&tx&log&builder&target&Target&Word&Code&Rest).
pose proof Rest as(Child&Exec&_&Layout&_).
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)first preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Ydfn input ctxt s0 k first fin lower bs pl rows n bo arr ret D(reached_trans _ _ _ _ _ _ At First)U P ltac:(lia)Run ltac:(lia)B Group Floor KeyLo)as(a&z&c&m&rc&g&A&E&_&RootAt&_&Paid&_&_&_&finish&fee&value&_&Fee&_&_&_&_&All&_).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(a=after)by(exact(YQe first a after(YN _ _ Cs _ _(reached_trans _ _ _ _ _ _ At First))A Prep));subst a.
rewrite Exec in E;injection E as<- _.
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Paid|];split;[exists rc,fee;exact(conj Fee All)|];split;[exact Target|];split;[exact Code|split;[|exact Rest]].
intros q probe Reach Eq;apply(YdZe input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P q probe Reach);now rewrite Eq,Word.
Qed.
End QbXH.
Module QbXI.
Import Qby QaH.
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
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import ProtectedGlobal.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import ProtectedGlobal.
Import Qaiw.
End QbXI.
Module QbXJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap Qaa QZ Qez QaG Qadk Qak Qam QaO QaK QaQ QaB QaA QJ Qgj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Ynz s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Ynz t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbT _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qadm Qa4 QdX.
Lemma heap_away_child child a:YH child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L&Bound&_)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YgMo {F}(s t:state 64 F)child a:mapped s ->YH child ->YF s child ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(YdCr,s)=(None,t) ->locals t=locals s/\YF t child/\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in*.
destruct(YEV en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YEV en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YF mid child);unfold YF;rewrite(YbU _ _(YbM _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Yayd en mid child left spill v Ev L0 S Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YgMp {F}(s t:state 64 F)child err a:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(YdCs,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YEV en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YEV en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(Yaye en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YgMq {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err -> (forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->a<>(msg+n2w 48)%w ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfP(strlit "ev")200)(Const(n2w 0)))(Seq YdCr(Seq YdCs YdCv))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybr _ _ _ _ First)as(Lu&Gu),(Ybr _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbT _ _ _ _ _ _(Ybj s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&_&Wu).
destruct(YbT _ _ _ _ _ _(YdQ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YgMo y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YgMp z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(Ybl7 YdCv last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCv eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply Low;lia].
Qed.
End QbXJ.
Module QbXK.
Import QaD Qaa.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qap Qbv Qbe QaJ Qau QadQ QjU QcU Qfu Qb2 Qbh Qa9 QBp.
Lemma YgMr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YfF s floor child a b ->Ybi s child msg ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[48] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) -> (forall off,off=168 \/off=176 ->Yl t child off=Yl s child off) ->YfF t hp child a b/\Ybi t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yn in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdBo s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&_&_&Fence&Top&First&_).
assert(h=hp)by(change(Yn s h)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[48] ->i<=168)by(intros i[<-|[]];lia).
assert(P:forall r,YaT s hp r ->Yau owns r ->YaT t hp r).
{ intros r Row Sep;apply(Yfc s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YU in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[]];lia]. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YfF;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybi in*;rewrite !C,!M by auto;exact L.
Qed.
End QbXK.
Module QbXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap Qaa QZ Qez QaG Qadk QaK QaQ QaB QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Ynz s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Ynz t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbT _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qadm Qdw Qac Qa4 Qaw5 Qab Qdg Qadk Qadl Qadn QH4 Qai.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Q6W QaD QbXJ QbXK QjU Qb2 Qx5 QaJ.
Theorem YgMs {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->Ybi s child msg ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run Rt R L.
pose proof G as(hp&_&_&_&H&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YgMr s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt H R L Dom Byte).
- intros addr Bound Away;exact(YeF9 s t child msg bank err rv addr M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
- intros j J;unfold Yl;apply(YgMq s t child msg bank err rv _ M Fr Ev Msg Bank Err);try exact Run.
+intros off Small X Y Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(w2n hp<=scratchStart)in Hi;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YgMt {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->owns fence(w2n first-w2n fence) ->YaV h bs tx msg fence first owns ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->(forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->YfF h floor child a b ->Ybi h child msg ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run Cover R L.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCq start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:YaV u bs tx msg fence first owns)by(change(YaV(Yj u)bs tx msg fence first owns);now rewrite Frame).
apply(YgMs u t child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b(YI _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
- apply YcyG;exact(YC8 u bs tx msg fence first owns _ Cover Gu).
- exact(Yi5 h u _ _ _ _ Frame R).
- exact(YoC h u _ _(f_equal(@memory _ _)Frame)L).
Qed.
End QbXL.
Module QbXM.
Import Qby QaH.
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
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import ProtectedGlobal.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import ProtectedGlobal.
Import Qaiw.
End QbXM.
Module QbXN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap Qaa QZ Qez QaG Qadk QaK QaQ QaB QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Ynz s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Ynz t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbT _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qadm Qae Qac Qa4 Qaw5 Qab Qdg Qadk Qadl Qadn QH4 Qai.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj Qaku QeU QyM QaD QaJ Qaw6 Qajt Qbv.
Theorem YgMu {F}(s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Msg Bank Err((Rt&Code&Idx) &Ord)G Run;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 4)Yzq Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YeFA s t child bs tx msg fence first _ bank err rv M Fr Ev Msg Bank Err(or_intror(conj eq_refl eq_refl))G Run)as Gt.
assert(Pt:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a L Away;exact(YeF9 s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia)Away Run)).
split;[split;[exact(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Gt)|eapply(Ydei s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros a Fit Away;apply Keep;[exact Fit|apply Away;lia]]]|].
pose proof G as(h&_&_&_&Ptr&_&_&_&_&_&Top&End&_);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall j,j=152 \/j=160 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j J;unfold load_table;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|intros E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite(Slots 152(or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Ord.
Qed.
Theorem YgMv {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->Yff h bs pl rows n bo arr tx log builder msg fence first ->Ydg h bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->Yff t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P At Time Fr Ev Msg Snap Ix G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCq start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:Ydg u bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj u)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
pose proof(lookup_handles_data h u bs pl rows n bo arr tx log builder msg fence first Ix(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Iu.
apply(YgMu u t child bs pl rows n bo arr tx log builder msg fence first bank err rv(YI _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End QbXN.
Module QbXO.
Import QDF Qby QaD QaH QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QgW QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac Qaj QhI Qan Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk Qbr Qm6 QBU QyW Qch Qln Qba QFz QxH Qij Qbk Qa4 Qac QaG QjU Qb2 QJy Qx5 Qbv QFM Qcu Qacb Qco.
Import Qais Qait Qes QcS Qag ProtectedGlobal.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac Qaj QhI Qan Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk Qbr Qm6 QBU QyW Qch Qln Qba QFz QxH Qij Qbk Qa4 Qac QaG Qacz.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import Qaiv.
Import Qais Qait Qes QcS Qag ProtectedGlobal.
Import Qaiw Qake Qakf QyM QeU Qakg Qakj Qakl Qakq Qa2.
Theorem YgMw input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand hp0 account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->YfF s hp0 child account storage ->Ybi s child msg ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Ya sys(strlit "target")operand ->Yl s msg 104=Word operand ->Yhs s child ->exists raised finish hp acc,(raised=true ->Ybw s child 64<3000) /\Yff finish bs pl rows n bo arr tx log builder msg fence first/\YfF finish hp child acc storage/\Ybi finish child msg/\Ydg finish bs pl rows n bo arr tx log builder msg fence first/\YD1 raised s finish t(ValWord child) /\FLOOKUP(globals finish)journal_key=FLOOKUP(globals s)journal_key/\YF finish child/\memaddrs finish=memaddrs s/\be finish=be s/\(raised=false ->(Yhs finish child/\Yl finish child 16=Yl s child 16/\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\Yl finish rec 16=Yl s rec 16)) /\Yl finish msg 32=Yl s msg 32/\dispatch_startup_fields s finish child msg/\(Yl finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run BoundTarget Operand Stack.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yd8H s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit)].
{ exists false,s,hp0,account;split;[discriminate|];split;[exact Ix|];split;[exact Rows|split;[exact Links|]];split;[exact Group|split;[exact Skip|split;[reflexivity|split;[exact(proj1(proj2 Layout))|split;[reflexivity|split;[reflexivity|]]]]]].
intros _;split;[exact(conj Stack(conj eq_refl(fun _ C _ _=>conj C eq_refl)))|split;[reflexivity|split;[|right;reflexivity]]];destruct Inputs as(ptr&_&_&To&_&Code&Flag&_);exact(conj Link(conj Flag(or_intror(eq_trans Code(eq_sym To))))). }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w).
{ intros f Choice;apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:YfF depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))Rows)).
pose proof(YoC s depth _ _ Mem Links)as Ld.
pose proof(lookup_handles_data s depth bs pl rows n bo arr tx log builder msg fence first Ix Eq ltac:(now rewrite(proj2 Md),(proj2 M))(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit)))as Id.
pose proof(lookup_handles_data depth dispatch bs pl rows n bo arr tx log builder msg fence first Id(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Ie.
destruct(Yde5 input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ie Ge Order Floor Ord hp0 account storage(Yi5 depth dispatch _ _ _ _ Frame Rd)(YoC depth dispatch _ _(f_equal(@memory _ _)Frame)Ld)LA LB Eval)as(gate&z&hp1&Gate&Body&Same&G&Ig&Pair&WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ dispatch _ _(proj1 Me)dispatch_keeps_ev Gate));exact Edispatch).
pose proof(reached_trans _ _ _ _ _ _ Child From)as Active.
destruct(Yde4 input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P Time Edispatch Cells(proj2 LinkE)Egate Rec G Ig Order Floor Pair WarmLinks LA LB Ord Body)as(Iz&top&acc&Rz&Lz).
assert(HandleG:YdH gate child msg).
{ exists(load_table(memory gate)child 168);split;[exact Egate|split;[apply Ybx|rewrite(proj1 WarmLinks);apply Ybx]]. }
pose proof(Yd7f input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Active Gate U P Time Edispatch Cells Rec(proj2 LinkE)G Order Floor(fun _=>HandleG)Body)as Gz.
assert(Fz:Yj finish=Yj z)by(now rewrite End,Same).
assert(J:FLOOKUP(globals finish)journal_key=FLOOKUP(globals depth)journal_key).
{ apply(Yd8I depth finish child msg te _ Md Ev Rec Cells K Sized Te Zero PrepRun);destruct raised;reflexivity. }
pose proof(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun)as GEv.
assert(Fields:raised=false ->(Yhs finish child/\Yl finish child 16=Yl s child 16/\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\Yl finish rec 16=Yl s rec 16)) /\Yl finish msg 32=Yl s msg 32/\dispatch_startup_fields s finish child msg/\(Yl finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
{ intros ->;split.
2:{ assert(O:YgY dispatch(child+n2w 112)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
split.
{ pose proof(YdeD input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as R32.
change(Yl(Yj finish)msg 32=Yl s msg 32);rewrite End;change(Yl ended msg 32=Yl s msg 32);rewrite R32.
change(Yl(Yj dispatch)msg 32=Yl s msg 32);rewrite Frame;unfold Yl;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem). }
destruct(Yd8b input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Transfer&Code).
assert(Oe:Yl dispatch msg 104=Word operand).
{ change(Yl(Yj dispatch)msg 104=Word operand);rewrite Frame;change(Yl depth msg 104=Word operand);unfold Yl;rewrite Mem;exact Operand. }
pose proof(Yda5 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval BoundTarget Oe)as WordOr.
split.
2:{ change(Yl(Yj finish)msg 168=Word(n2w 1) \/memory(Yj finish)operand=memory s operand);rewrite End;destruct WordOr as[Flag|Held];[now left|right];change(memory ended operand=memory s operand);rewrite Held;change(memory(Yj dispatch)operand=memory s operand);rewrite Frame;change(memory depth operand=memory s operand);now rewrite Mem. }
destruct InputsE as(ptr&_&_&To&_&CodeAddr&Flag&_).
assert(Target:Yl dispatch msg 24=Yl s msg 24)by(change(Yl(Yj dispatch)msg 24=Yl s msg 24);rewrite Frame;change(Yl depth msg 24=Yl s msg 24);unfold Yl;now rewrite Mem).
change(dispatch_startup_fields s(Yj finish)child msg);rewrite End;change(dispatch_startup_fields s ended child msg).
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|destruct Code as[Disabled|NoChange];[now left|right;congruence]]]. }
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgY dispatch(child+n2w j)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yda2 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
split.
2:{ split;[exact(Words 16 ltac:(cbn;auto))|].
intros rec Cur Low Gap;split.
{ pose proof(YbU _ _(@Yoh _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)PrepRun)as GC;rewrite GC,Gl;exact Cur. }
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;apply Yq;pose proof(w2n_lt child);lia).
assert(O:YgY dispatch y)by(exact(Yde6 start s depth dispatch lower child rec y M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At Cur ltac:(lia))).
pose proof(YdeB input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))ltac:(lia)O Eval)as Held.
change(memory(Yj finish)y=memory s y);rewrite End;change(memory ended y=memory s y);rewrite Held.
change(memory(Yj dispatch)y=memory s y);rewrite Frame;exact(f_equal(fun m=>m y)Mem). }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:YeK(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(Yda3 depth finish rv _(proj1 Md)O PrepRun)as(f&p&FpEnd&Sz&Both).
pose proof(YbU _ _(@Yoh _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists raised,finish,top,acc;split.
{ intros Raised;subst raised.
assert(Orders:forall j,List.In j[64;192] ->YgY dispatch(child+n2w j)%w).
{ intros j slot;apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
destruct slot as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdeK input ctxt s0 k sys dispatch ended true val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord 168(or_introl eq_refl))Orders Eval)as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
change(Ybw dispatch child 64<3000)in Result;unfold Ybw,Yl;rewrite<-In;exact Result. }
split;[exact(lookup_handles_data z finish bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Fz)(f_equal(@memaddrs _ _)Fz)(f_equal(@be _ _)Fz))|];split;[exact(Yi5 z finish _ _ _ _ Fz Rz)|split;[exact(YoC z finish _ _(f_equal(@memory _ _)Fz)Lz)|]];split;[change(Ydg(Yj finish)bs pl rows n bo arr tx log builder msg fence first);now rewrite Fz|split;[exact Exit|split;[now rewrite J,Gl|split;[unfold YF;now rewrite GEv|]]]].
pose proof(evaluate_invariants _ _ _ _ PrepRun)as(DomF&_&ByteF&_);split;[now rewrite DomF,(proj2 Md),(proj2 M)|split;[rewrite ByteF;exact(Qbk.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|exact Fields]].
Qed.
End QbXO.
Module QbXP.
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
Import QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qab QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qah QbP QiB Qac QHK QyN Q0u QZJ Qai QaQ QaM QzZ QS8 QaYl QfF Qap QBz Qgk Qqk Qct Qco QjY Qlr.
Theorem YgMx input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ya9 s child rec/\Yl s child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycva start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQu op)by(exists fp,sp;auto 7).
destruct(YbQv op z ret(YN _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(Ye8 input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YH7 op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybx op msg 120)Run)as Len.
pose proof(YIz op z _ Mo Arena Run Logic.I)as Az.
destruct(YV4 op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybx op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&Height);rewrite Ret in Ret';injection Ret' as<-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|change(Yl(Yj s)c 16=panSem.Word(n2w 0));now rewrite End].
change(Ya9(Yj s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es.
Qed.
End QbXP.
Module QbXQ.
Import QaH Qaa.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qbr Qh6 Qap Qsh Qch QbQ Qby QaG Qa7.
Lemma YgMy {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Yl t ev 16=Yl s ev 16.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->YczN t ev rec(ev+n2w i)%w(Yl s ev i)).
{ intros i In;apply(YczP s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply YdI in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep 16 ltac:(cbn;auto)))).
Qed.
End QbXQ.
Module QbXR.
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
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa QC2 QA9 QgH Qaj Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import QfP QFX Qct QbXQ.
Lemma YgMz {F}(s t:state 64 F)ev:Yx t=Yx s ->Yl t ev 16=Yl s ev 16.
Proof. intro E;unfold Yl;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem YgN0 {F}(s t:state 64 F)ev rec ret:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->YkC s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yl t ev 16=Yl s ev 16.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&Cur&Empty&St).
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Yl before ev 16=Yl s ev 16/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(YgMz s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)(Yd8x s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(YiU s st ev rec Same Live)as(V&R&B&P).
pose proof(YgMy st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YYP st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_&Cu&_).
split;[rewrite(YgMz u before ev(f_equal(@Yx F)Res)),Height;exact(YgMz s st ev Same)|change(FLOOKUP(globals(Yj before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H&CurB);rewrite(YgMz last t ev End),<-H.
destruct(YLE _ _ _ _ CurB Tail)as(_& [Same|(_&Safe)]);unfold Yl;[now rewrite Same|apply Safe].
intro E;apply(f_equal w2n)in E;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbXR.
Module QbXS.
Import QDF Qby QaD QaH QaU Qai.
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
Import Qaj QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qac Qaj QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk Qm6 Qba Qac QaG Qaw6 Qbk Qad0 QazQ Qaiw Qes QbXI QbXL QjU Qb2 Qx5 QJy Qat QbXM QbXN QyM QeU QbXO QbXP QbXR Qaim Qa2.
Theorem YgN1 input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->YfF s floor child account storage ->Ybi s child msg ->w2n bs<=w2n(Yo account) ->w2n bs<=w2n(Yo storage) ->Ya s(strlit "msg")msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Ya sys(strlit "target")operand ->Yl s msg 104=Word operand -> ((exists hp acc,Ybw s child 64<3000/\Yff t bs pl rows n bo arr tx log builder msg fence first/\YfF t hp child acc storage/\Ybi t child msg/\Ydg t bs pl rows n bo arr tx log builder msg fence first) \/exists post hp acc,Yff post bs pl rows n bo arr tx log builder msg fence first/\YfF post hp child acc storage/\Ybi post child msg/\reached YaA s prepared post/\evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\YF post child/\(Yhs post child/\Yl post child 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) /\Yl post rec 16=Word(n2w 0))) /\Yl post msg 32=Yl s msg 32/\dispatch_startup_fields s post child msg/\(Yl post msg 168=Word(n2w 1) \/memory post operand=memory s operand) /\Ydg post bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Msg Run Target Operand.
assert(AtPrep:reached QG.entry_call start preparation s).
{ eapply reached_child;[eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Sys Child)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(U0:YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P0:YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
assert(Ts:lower<=clock s)by(pose proof(YaP _ _ _ _ Child);pose proof(evaluate_clock _ _ _ _ Run);rewrite Run in*;cbn[snd]in*;lia).
destruct(YgMx input ctxt s0 k lower s D U0 P0 AtPrep Ts)as(c&rec&_&LowRec&GapRec& (A&CurRec&_&Stack) &Zero).
pose proof(proj1(proj2 Layout))as V;unfold YF in A,V;rewrite V in A;injection A as<-.
destruct(YgMw input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage D Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run Target Operand Stack)as(raised&finish&hpf&acc&Rejected&Ifin&Rf&Lf&G&Exit&J&Ev&Df&Bf&Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root.
destruct raised.
- left;destruct Exit as(h&last&At&Frame&Handler&End&Names&Snap).
assert(Eh:YF h child)by(change(YF(Yj h)child);now rewrite Frame).
assert(Gh:Ydg h bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj h)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;rewrite Names;exact Msg).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Child At))as Tc;rewrite Handler in Tc;cbn[snd]in Tc;pose proof(evaluate_clock _ _ _ _ Handler)as Th.
pose proof(YeFB start h last lower child bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first) (ValWord child)M(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J) (or_intror(conj eq_refl eq_refl))Gh Handler)as Final.
destruct(YgMt start h last lower child bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first) (ValWord child)pl rows n bo arr log builder hpf acc storage M(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J) (or_intror(conj eq_refl eq_refl))Gh Handler(fun _ _ I=>I) (Yi5 finish h _ _ _ _ Frame Rf)(YoC finish h _ _(f_equal(@memory _ _)Frame)Lf))as(hp&Rz&Lz).
pose proof(lookup_handles_data finish h bs pl rows n bo arr tx log builder msg fence first Ifin(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Ih.
pose proof(YgMv start h last lower child bs pl rows n bo arr tx log builder msg fence first(ValWord child)M(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J)Ih Gh Handler)as Il.
exists hp,acc;split;[exact(Rejected eq_refl)|];split;[exact(lookup_handles_data last t bs pl rows n bo arr tx log builder msg fence first Il(f_equal(@Yx _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End))|];split;[exact(Yi5 last t _ _ _ _ End Rz)|split;[exact(YoC last t _ _(f_equal(@memory _ _)End)Lz)|]].
change(Ydg(Yj t)bs pl rows n bo arr tx log builder msg fence first);now rewrite End.
- right;destruct Exit as(post&At&Eq&Tail);exists post,hpf,acc;split;[eapply(lookup_handles_data finish);[exact Ifin|exact Eq|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbk.reached_byte_order _ _ _ _ At)]|];split;[apply(child_rows_data finish post);[exact(f_equal fst Eq)|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbk.reached_byte_order _ _ _ _ At)|exact Rf]|split;[exact(YoC finish post _ _(f_equal fst Eq)Lf)|]];split;[exact At|split;[exact Tail|split]].
+unfold YF;rewrite(f_equal snd Eq:globals post=globals finish);exact Ev.
+split.
{ destruct(proj1(Fields eq_refl))as(Ps&Hs&Keep).
split;[exact(Yd9E finish post child Eq Ps)|split;[rewrite(YgMz finish post child Eq),Hs;exact Zero|]].
destruct(YdZo input ctxt s0 k s D AtPrep)as(saved&Current&Tag);rewrite CurRec in Current;injection Current as<-.
destruct(Keep rec CurRec LowRec GapRec)as(Cf&Tf);exists rec;unfold Yl in*;rewrite(f_equal fst Eq:memory post=memory finish),(f_equal snd Eq:globals post=globals finish);exact(conj Cf(eq_trans Tf Tag)). }
split;[exact(eq_trans(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Eq)) (proj1(proj2(Fields eq_refl))))|].
destruct(proj2(proj2(Fields eq_refl)))as(F&Choice);split.
*unfold dispatch_startup_fields,Yl in*;rewrite(f_equal fst Eq:memory post=memory finish);exact F.
*split;[unfold Yl in*;rewrite(f_equal fst Eq:memory post=memory finish);exact Choice|].
apply(Yd4A finish post bs pl rows n bo arr tx log builder msg fence first _(fun _ _ H=>H)G Eq).
-- rewrite Df,(proj2(path_mapped _ _ _ _ M Root)),(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)));reflexivity.
-- rewrite Bf;exact(Qbk.reached_byte_order _ _ _ _ At).
Qed.
End QbXS.
Module QbXT.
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
Import Qck Qam QZ QN QT.
Open Scope N_scope.
Import Qib.
Local Opaque evaluate Yi.
Lemma YgN2(dst:word 64) (w:word_lab 64)dm m m':mem_stores dst[w]dm m=Some m' ->m' dst=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[|discriminate].
intros[= <-];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma YgN3(dst:word 64) (w:word_lab 64)dm m m':mem_stores dst[w]dm m=Some m' ->dm dst.
Proof. cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[intros;assumption|discriminate]. Qed.
Lemma YgN4 {F} (s t:state 64 F)rec:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yb34,s)=(None,t) ->memaddrs s(rec+n2w 24)%w/\ exists w,Yl t rec 24=panSem.Word w/\FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_locals dec_clock globals]in E.
change(globals(dec_clock s))with(globals s)in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[v|]eqn:V;[|discriminate E].
destruct(_<=?_)eqn:Size;[|discriminate E].
destruct(_&&_)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as[Shape _];apply bool_decide_spec in Shape;destruct v as[atom|fields|nm fields];try discriminate Shape.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Yrm)in E.
cbn[Yrm evaluate_body]in E.
match type of E with context[eval ?u(YfP _ _)]=>rewrite(YdQ u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as<-.
split;[exact(YgN3 _ _ _ _ _ Store)|].
destruct atom as[w];exists w;split;[|exact V].
change(m(rec+n2w 24)%w=panSem.Word w).
exact(YgN2 _ _ _ _ _ Store).
Qed.
Import QaB QcA QaM QaH.
Theorem YgN5 {F} (s u:state 64 F)rec:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(Ylo "frame_start")Ycj u prepared s ->memaddrs s(rec+n2w 24)%w/\ exists w,Yl u rec 24=panSem.Word w/\ FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur Path;destruct(YfS _ _ _ _ _ Path)as(t&E&Data).
destruct(YgN4 _ _ _ C Cur E)as(Dom&w&At&Key);split;[exact Dom|].
pose proof(f_equal fst Data:memory t=memory u)as Mt.
pose proof(f_equal snd Data:globals t=globals u)as Gt.
exists w;split.
- exact(eq_trans(eq_sym(f_equal(fun m=>m(rec+n2w 24)%w)Mt))At).
- exact(eq_trans(eq_sym(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))Key).
Qed.
End QbXT.
Module QbXU.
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
Import Qam QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal QcO.
Import Qbr QQ Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal Qam QQ.
Import Parameters.
Import Qa5A Qib QcA QaM QaB Qck QaH QbBA QaBD QvL QfD QcO.
Import alignment.
Lemma YgN6 {F}(s u:state 64 F)rec:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(Ylo "frame_start")Ycj u prepared s ->Yl u rec 16=Yl s rec 16.
Proof.
intros C Cur Path;destruct(YfS _ _ _ _ _ Path)as(t&E&Data).
destruct(YXY _ _ _ C Cur E)as(_&W).
unfold Yl;pose proof(f_equal fst Data:memory t=memory u)as Mt;rewrite<-Mt.
apply W;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate.
Qed.
Lemma YgN7 {F}(s:state 64 F)child rec:mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->memaddrs s(rec+n2w 24)%w ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yl s rec 16=panSem.Word(n2w 0) ->YfAJ s rec ->YdD3 s.
Proof.
intros M Fr Low Gap Dom Cur Kind(w&At&Key).
assert(Al:aligned 3(rec+n2w 24)%w=true)by(apply YbZP;rewrite<-(proj2 M);exact Dom).
apply aligned_iff in Al;change(w2n(rec+n2w 24)%w mod 8=0)in Al;rewrite Yq in Al by(pose proof(w2n_lt child);lia).
assert(FrR:YH rec).
{ destruct Fr as(Base&Top&Alg);unfold YH;split;[exact Low|split;[lia|]];apply aligned_iff;change(w2n rec mod 8=0);lia. }
pose proof(YOd s _ _ _(YdQ s _ rec 16 Cur) (Ycr s rec 16 M FrR ltac:(lia)eq_refl)Kind)as K.
change(eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)))in K.
split;[unfold Yl5;cbn[eval];rewrite K;reflexivity|right;exists w;split;[exact(YOd s _ _ _(YdQ s _ rec 24 Cur)Dom At)|exact Key]].
Qed.
End QbXU.
Module QbXV.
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
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import Qib Qck QcA QaH QaM QaB QbXR.
Lemma YgN8 {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(Ylo "frame_start")Ycj u prepared s ->Yl u ev 16=Yl s ev 16.
Proof.
intros C Fr Gap R Path;destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY s last rec C R Snap)as(_&Keep);rewrite(YgMz last u ev(eq_sym Same));unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbXV.
Module QbXW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QbXH Qb8 Qji Qb2 QZ QT QU Qx5 Q8s QcM Qan Qaa QbQ Qap Qbk QaG Qah QaI QbXS Qg4 QbP QX2 QdJ QaM QyM QQ QaH QakU Qba QSS QeU Qac Qai QAs QalG QbBA QbXR Qct Qd8 Qaf QJ QaU Qab Qaj Qgm QvL Qck QfF QY QaJ QN QadF QbXT QVY QbXU QazT QbXV QadR Qad1 QG Qa2 Qge QbU QfP Qae QfU Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YgN9 input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->lower<=clock first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs/\YE9 first bo arr(n2w 0) /\forall fin result,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return result),fin) ->lower<=clock fin ->exists after last frame msg before returned out tx log builder fence first_tab, (Yaj bs tx/\w2n YG<=w2n bs) /\reached(Yh guestFn_process_unchecked_system_transaction)first YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (exists launch en mid rv head done_ ret ptr,reached YaA after Ycj launch/\sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\ Ydg launch bs pl rows n bo arr tx log builder msg fence first_tab/\Yl launch frame 112=Word msg/\Yl launch msg 136=Word(n2w 0) /\ (Yl launch msg 168=Word(n2w 1) \/Yl launch msg 104=Word ptr) /\ reached Ycj launch(Yh guestFn_frame_start)en/\evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Ycj launch driver head/\Yj head=Yj mid/\evaluate(driver,head)=(Some(panSem.Return ret),done_) /\Yj last=Yj done_/\(exists fee n,(fee=0 \/fee=100 \/fee=3000) /\spendable head frame+fee<=30000000/\YBo 1 head=Some n/\n+fee<=30000002) /\ Yff head bs pl rows n bo arr tx log builder msg fence first_tab/\(exists rec acc store,YH frame/\scratchStart<=w2n rec/\w2n rec+104<=w2n frame/\Ya9 head frame rec/\Ydk head bs pl rows n bo arr tx log builder msg fence first_tab frame acc store) /\Yl head frame 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\YfAJ head rec) /\YdD3 head/\Yl head frame 112=Word msg/\Yl head msg 32=Word ptr/\YdD2 head bs pl rows n bo arr tx log builder msg fence first_tab) /\ reached(Yh guestFn_process_unchecked_system_transaction)first Yec before/\Ya before(strlit "out")out/\Yj before=Yj returned.
Proof.
intros D start At Entry Frame Cut U P.
destruct(YgMn input ctxt s0 k b first lower D At Entry Frame Cut U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret SysRun Ord.
destruct(Rows fin ret SysRun Ord)as(after&last&frame&msg&te&before&returned&out&tx&log&builder&operand&InitialGas& (rc0&fee&Fee&Credit) &Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first_tab&G&Ix&hp0&other&Hp&Linked&Links& (a&btab&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
assert(Tm:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,first))))by(rewrite SysRun;cbn;lia).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as B.
exists after,last,frame,msg,before,returned,out,tx,log,builder,fence,first_tab;split;[exact(conj Order Floor)|];split;[exact Site|split;[exact Run|split;[|exact Inc]]].
destruct(YgN1 input ctxt s0 k first after last lower frame msg te bs pl rows n bo arr tx log builder fence first_tab operand hp0 a btab D B Site U P Tm Layout Link Empty Inputs Ix G Order Floor Handle Both Links LA LB Name Run Target CodeAtOpen)as[(hp&acc&Insufficient&Il&Rf&Lf&Early)|(post&hpost&acc&Ip&Rpost&Lpost&Ready&Done&Ev& (Placed&PostHeight&saved&SavedCur&SavedKind) &Recipient32&Fields&PostWord&Group)];[unfold Ybw in Insufficient;rewrite InitialGas in Insufficient;vm_compute in Insufficient;discriminate|].
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&launch_exit&Path&Go&_&End).
destruct(Ykq _ _ _ _ _ Path _ _ End)as(z&Back&Final);rewrite Done in Back;injection Back as<-.
assert(U':YC QG.entry_call start(lower+1))by(intros p aa f args body ls sh Pair R Here Enter T Aren;exact(U p aa f args body ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag aa sp fp R T;exact(P tag aa sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ B Site)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Ra Ready)as Rp;pose proof(reached_trans _ _ _ _ _ _ Ra Go)as Ru.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Site Go))as Tu;rewrite End in Tu;cbn[snd]in Tu.
pose proof(evaluate_clock _ _ _ _ End)as Tu0;pose proof(Yas _ _ _ _(YJm _ _ _ _ _ Path _ _(reached_root prepared post)))as Tp.
destruct(Yd8d input ctxt s0 k lower post u bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Rp ltac:(lia)Path Group)as(Gl&Gu).
assert(Eu:YF u frame)by(unfold YF;now rewrite Gl).
destruct(Y0a input ctxt s0 k lower u frame D U' P' Ru ltac:(lia)Eu)as(rec&Fr&Cur&Low&Gap).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mstart:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
destruct(YdBr post u bs pl rows n bo arr tx log builder msg fence first_tab frame hpost acc btab rec(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Group)Rpost Lpost ltac:(now rewrite(proj2(path_mapped _ _ _ _ Mstart Ru)),(proj2(path_mapped _ _ _ _ Mstart Rp)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Ru),(Qbk.reached_byte_order _ _ _ _ Rp);reflexivity) (YN _ _ Cs _ _ Rp)Gl Cur Fr Low Gap Path)as(hu&RuRows&Lu).
destruct(Yd8f after post u frame msg rec(YN _ _ Cs _ _ Rp)Gl Fr Cur Low Gap(proj1 Empty)Path Fields)as(L&F&A).
destruct Inputs as(ptr&Base&Fit&To&Target32&CodeAt&_);rewrite CodeAt in CodeAtOpen;injection CodeAtOpen as<-.
destruct(Yd91 input ctxt s0 k lower u launch_exit frame bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Ru ltac:(lia)Eu Gu End)as(en&mid&rv&head&done_&result&StartAt&EntryFrame&Started&Head&HeadFrame&Drive&ExitFrame&StartTables).
assert(Choice:Yl u msg 168=Word(n2w 1) \/Yl u msg 104=Word ptr)by(now rewrite To in A).
exists u,en,mid,rv,head,done_,result,ptr;split;[exact Go|split;[exact Base|split;[exact Fit|split;[exact Gu|split;[exact L|split;[exact F|split;[exact Choice|split;[exact StartAt|split;[exact Started|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[exact(eq_trans Final ExitFrame)|]]]]]]]]]]]]].
pose proof(w2n_lt frame)as Fr64.
pose proof(YdBV post u rec(YN _ _ Cs _ _ Rp)Gl Cur Low ltac:(lia)Path)as HeapWord.
assert(Try:Yl u msg 168=Word(n2w 1) \/YUm u ptr).
{ destruct PostWord as[Off|Preserved].
- left;unfold Yl;rewrite HeapWord;[exact Off|rewrite Yq;pose proof(proj1 Empty);change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia].
- right;apply(Test Ycj u Ru);rewrite HeapWord;[exact Preserved|].
pose proof Gu as(hp&old&fresh&warm&_&_&Hi&Bf&Tf&Mf&Top&Hfirst&_);change(w2n Yy)with scratchStart in Hi;lia. }
assert(Q:YkC u frame).
{ destruct Choice as[Disabled|Address].
- destruct(Yl u msg 104)as[code]eqn:Code;exists msg,code;auto 8.
- exists msg,ptr;split;[exact L|split;[exact F|split;[exact Address|destruct Try;auto]]]. }
assert(EmptyPost:empty_word post)by exact(Ye8 input ctxt s0 k _ _ post(strlit "evm_empty")D Rp ltac:(cbn;auto)).
assert(Cpost:FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gl.
destruct(Credit post(reached_trans _ _ _ _ _ _ Site Ready))as(RootCredit&Balance).
pose proof(proj1(proj2 RootCredit))as Cr;rewrite Cpost in Cr;injection Cr as<-.
pose proof(Ye8 input ctxt s0 k _ _ u(strlit "evm_empty")D Ru ltac:(cbn;auto))as EmptyU.
destruct(Ydfq post u en mid head frame rec rv fee(path_mapped _ _ _ _ Mstart Rp)EmptyU(path_mapped _ _ _ _ Mstart Ru)Fr Gap RootCredit Balance Path Q EntryFrame Started HeadFrame)as(_&Budget&v&Meter&Max).
split;[exists fee,v;exact(conj Fee(conj Budget(conj Meter Max)))|].
pose proof(YeYt post u frame rec(YN _ _ Cs _ _ Rp)Fr Gap(conj Ev(conj Cpost(conj EmptyPost Placed)))Path)as StackU.
assert(Map:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite EntryFrame;exact(path_mapped _ _ _ _ Map Ru)).
assert(Se:Ya9 en frame rec)by(change(Ya9(Yj en)frame rec);now rewrite EntryFrame).
assert(Qe:YkC en frame)by(change(YkC(Yj en)frame);now rewrite EntryFrame).
pose proof(YdB5 en mid frame rec rv Me Fr Gap Se Qe Started)as Sm.
assert(Sh:Ya9 head frame rec)by(change(Ya9(Yj head)frame rec);now rewrite HeadFrame).
assert(Ge:Ydg en bs pl rows n bo arr tx log builder msg fence first_tab)by(change(Ydg(Yj en)bs pl rows n bo arr tx log builder msg fence first_tab);now rewrite EntryFrame).
pose proof Group as(hp&_&_&_&HpostIx&Al&Hi&_).
assert(Pu:Yn u hp)by(unfold Yn;rewrite Gl;exact HpostIx).
destruct(Yddq post u bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ip Group HpostIx Pu Al(conj(N.le_refl _)Hi)ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite(proj2(path_mapped _ _ _ _ Map Ru)),(proj2(path_mapped _ _ _ _ Map Rp)))ltac:(now rewrite(Qbk.reached_byte_order _ _ _ _ Ru),(Qbk.reached_byte_order _ _ _ _ Rp))ltac:(intros addr Lb _;apply HeapWord;change(w2n hp<=scratchStart)in Hi;lia))as(_&Iu).
pose proof(lookup_handles_data u en bs pl rows n bo arr tx log builder msg fence first_tab Iu(f_equal(@Yx _)EntryFrame)(f_equal(@memaddrs _ _)EntryFrame)(f_equal(@be _ _)EntryFrame))as Ie.
pose proof(YgN8 post u frame rec(YN _ _ Cs _ _ Rp)Fr Gap Cpost Path)as SnapHeight.
assert(StartHeight:Yl en frame 16=Word(n2w 0))by(change(Yl(Yj en)frame 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans SnapHeight PostHeight)).
pose proof(YgN0 en mid frame rec rv Me Fr Gap Se Qe Started)as MidHeight.
assert(HeadHeight:Yl head frame 16=Word(n2w 0))by(change(Yl(Yj head)frame 16=Word(n2w 0));rewrite HeadFrame;exact(eq_trans MidHeight StartHeight)).
destruct Se as(Een&Cen&Ben&Pen).
destruct(YdBs en mid bs pl rows n bo arr tx log builder msg fence first_tab frame hu acc btab rec rv(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _ Ge) (Yi5 u en _ _ _ _ EntryFrame RuRows)(YoC u en _ _(f_equal(@memory _ _)EntryFrame)Lu)Me Ben Een Cen Fr Low Gap Qe Started)as(hm&Rmid&Lmid).
destruct(Yd8z en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started)as(Keys&Keep).
assert(Pen0:Yn en hp)by(change(Yn(Yj en)hp);now rewrite EntryFrame).
assert(Pm:Yn mid hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact Pen0).
pose proof(evaluate_invariants _ _ _ _ Started)as(Dom&_&Byte&_).
destruct(Yddq en mid bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ie Ge Pen0 Pm Al(conj(N.le_refl _)Hi) (Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto))Dom Byte)as(_&Im).
{ intros addr H _;pose proof(proj1 Fr)as BaseFr;pose proof(proj1(proj2 Fr))as EndFr;change(w2n frame+280<=2965299200)in EndFr;change(w2n hp<=scratchStart)in Hi;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
split;[exact(lookup_handles_data mid head bs pl rows n bo arr tx log builder msg fence first_tab Im(f_equal(@Yx _)HeadFrame)(f_equal(@memaddrs _ _)HeadFrame)(f_equal(@be _ _)HeadFrame))|].
split.
{ exists rec,acc,btab;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Sh|]]]].
split;[exact(YcyG _ _ _ _ _ _ _ _ _ _ _ _ _(StartTables Q))|split;[exists hm;exact(Yi5 mid head _ _ _ _ HeadFrame Rmid)|exact(YoC mid head _ _(f_equal(@memory _ _)HeadFrame)Lmid)]]. }
split;[exact HeadHeight|].
destruct(YgN5 post u rec(YN _ _ Cs _ _ Rp)Cpost Path)as(D24&Ju).
assert(Jh:YfAJ head rec).
{
assert(Je:YfAJ en rec)by(change(YfAJ(Yj en)rec);now rewrite EntryFrame).
pose proof(YfAK en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started Je)as Jm.
change(YfAJ(Yj head)rec);now rewrite HeadFrame. }
split;[exists rec;exact(conj(proj1(proj2 Sh))Jh)|split].
{ rewrite Cpost in SavedCur;injection SavedCur as<-.
pose proof(YgN6 post u rec(YN _ _ Cs _ _ Rp)Cpost Path)as Ku.
assert(Ke:Yl en rec 16=Word(n2w 0))by(change(Yl(Yj en)rec 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans Ku SavedKind)).
assert(Km:Yl mid rec 16=Word(n2w 0)).
{ unfold Yl in*;rewrite Keep;[exact Ke|].
pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top.
split;[intros i Mem|];intro Bad;apply(f_equal w2n)in Bad.
- assert(i<=192)by(repeat destruct Mem as[<-|Mem];try contradiction;lia);rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mh:mapped head)by(change(mapped(Yj head));rewrite HeadFrame;exact(YI _ _ _ _ Started Me)).
apply(YgN7 head frame rec Mh Fr Low Gap).
- rewrite(proj2 Mh),<-(proj2(path_mapped _ _ _ _ Map Rp));exact D24.
- exact(proj1(proj2 Sh)).
- change(Yl(Yj head)rec 16=Word(n2w 0));now rewrite HeadFrame.
- exact Jh. }
assert(TopFrame:w2n frame+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(MsgBound:w2n msg+176<=scratchStart).
{ destruct Group as(hh&_o&_f&_w&_&_&Limit&_&_&_&Fm&Ft&_).
change(w2n hh<=scratchStart)in Limit;lia. }
assert(A32:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;change scratchStart with 2952790016 in MsgBound;change(dimword 64)with 18446744073709551616;lia).
assert(B32:Yl u msg 32=Word ptr)by(unfold Yl;rewrite HeapWord by lia;exact(eq_trans Recipient32 Target32)).
assert(Two:Yl head frame 112=Word msg/\Yl head msg 32=Word ptr).
{ change(Yl(Yj head)frame 112=Word msg/\Yl(Yj head)msg 32=Word ptr);rewrite HeadFrame;change(Yl mid frame 112=Word msg/\Yl mid msg 32=Word ptr).
assert(LiveEn:Yl en frame 112=Word msg/\Yl en msg 32=Word ptr)by(change(Yl(Yj en)frame 112=Word msg/\Yl(Yj en)msg 32=Word ptr);rewrite EntryFrame;exact(conj L B32)).
unfold Yl;rewrite !Keep;[exact LiveEn| |];split.
- intros i I Bad;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia).
apply(f_equal w2n)in Bad;rewrite A32,Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite A32,Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Bad;assert(i<=192/\ i<>112)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(proj1 Two)|split;[exact(proj2 Two)|]].
destruct Sh as(Eh&CurHead&Bh&Ph);exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]];exact(conj Eh(conj CurHead(conj Bh(conj Ph(StartTables Q))))).
Qed.
End QbXW.
Module QbXX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbXA QbXW QG Qb8 QaH Qai Qab QJ QY QN QT Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YgNA input ctxt s0 k b sys fin rv lower bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->exists head,reached body sys driver head/\YgMg head bs.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(YgN9 input ctxt s0 k b sys lower D Beacon System Frame Time U P)as(bo&arr&pl&rows&n&bs1& (_&B&_) &_&Run).
assert(E:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite<-E,Bs in B;injection B as<-.
destruct(Run fin rv Exec Cut)as(after&last&ev&msg&before&returned&out&tx&log&builder&fence&tab& (Order&Front) &Site&Child&Branch&Inc).
destruct Branch as(launch&en&mid&r&h&done_&ret&target&Path&Base&End&_&_&_&_&_&_&Head&_&_&_&_&Ix& (rec&acc&store&Fr&Low&Gap&Stack&_) &Zero&_&_&Ptr&To&_).
exists h;split;[exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Head))|].
pose proof Ix as(((hp&_&_&_&_&_&Max&_&_&_&Room&Tab&_) &_) &_).
assert(Fit:w2n msg+40<=scratchStart)by(change(w2n hp<=scratchStart)in Max;clear -Max Room Tab;lia).
exists ev,rec,msg,target,pl,rows,n,bo,arr,tx,log,builder,fence,tab.
refine(conj Fr(conj Low(conj Gap(conj Fit(conj Ptr(conj To(conj _(conj _(conj Order(conj Front(conj(conj Stack Ix)_))))))))))).
- change(2701131776<=w2n target)in Base;lia.
- lia.
- unfold Ybw;rewrite Zero;reflexivity.
Qed.
End QbXX.
Module QbXY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbXX QfY Qb8 Qas QZ QT QaG QaH Qai Qaf QJ Qab QY QN QG Q1X.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YgNB {F}(head s:state 64 F)msg:= (forall ev,YF s ev ->Yl s ev 112=panSem.Word msg) /\ Yl s msg 32=Yl head msg 32.
Theorem YgNC input ctxt s0 k b sys fin rv lower bs head msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reached body sys driver head -> (forall ev,YF head ev ->Yl head ev 112=panSem.Word msg) ->exists target,Yl head msg 32=panSem.Word target/\ w2n target+20<=w2n bs/\ w2n msg+40<=scratchStart.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut At Slot.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgNA input ctxt s0 k b sys fin rv lower bs D Beacon System Frame Bs U P Exec Cut)as(h&Reach&Data).
assert(h=head)by exact(YYb sys h head(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon System))Reach At);subst h.
destruct Data as(ev&rec&cm&target&pl&rows&n&bo&arr&tx&log&builder&fence&tab&_&_&_&Fit&Ptr&To&_&End&_&_& (Stack&_) &_).
rewrite(Slot ev(proj1 Stack))in Ptr;injection Ptr as<-.
exists target;auto.
Qed.
Import HostMemory.
Section Root.
Variables head s:state 64 HostMemory.HostMemory.
Variables bs msg target:word 64.
Hypotheses(To:Yl head msg 32=panSem.Word target)(End:w2n target+20<=w2n bs)(Fit:w2n msg+40<=scratchStart).
Lemma YgND tx:YgNB head s msg ->selfbalance_ready s bs tx.
Proof.
intros(Link&Same)ev A;exists msg,target;split;[exact Fit|split;[exact(Link ev A)|]].
split;[rewrite Same;exact To|now left].
Qed.
End Root.
  Definition YgNE(head x:state 64 HostMemory.HostMemory)msg:= (exists ev,YF x ev/\Yl x ev 112<>panSem.Word msg) \/Yl x msg 32<>Yl head msg 32.
Lemma YgNF(head x:state 64 HostMemory.HostMemory)msg: ~YgNE head x msg ->YgNB head x msg.
Proof.
intros No;split.
- intros ev Active;apply NNPP;intro Bad;apply No;left;exists ev;auto.
- apply NNPP;intro Bad;apply No;now right.
Qed.
End QbXY.
Module QbXZ.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import QqS QbX9 QbXY QZ Qdr QaG Qsd Qbi QaJ Qat QaT Qae QbE Qkg Qa0.
Open Scope N_scope.
Definition YgNG {F}(s:state 64 F)tx:Prop:=exists spec hp row, (spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\ Yn s hp/\YaU s tx spec row/\Ybl s hp row/\ ~YeB s(Yo row) /\~YEv s row.
Lemma YgNH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first -> ~YgC s tx ->YgNG s tx.
Proof.
intros(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)Missing.
assert(Find:forall spec,(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) -> ~Ygp s tx spec ->YgNG s tx).
{ intros spec Kind No.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&row&post&Eq&Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group row InRow))as Ready.
assert(Bad:~YEv s row).
{ intro Linked;apply No;exists hp,row;exact(conj Ptr(conj(proj2(proj1 Binding))(conj Ready Linked))). }
exists spec,hp,row;exact(conj Kind(conj Ptr(conj Binding(conj Ready(conj(fun E=>Bad(or_introl E))Bad))))). }
destruct(classic(Ygp s tx(Build_record_table 24 52 56 32)))as[H|H].
- exact(Find _(or_intror eq_refl)(fun K=>Missing(conj H K))).
- exact(Find _(or_introl eq_refl)H).
Qed.
Lemma YgNI(head s:state 64 HostMemory.HostMemory)ev msg bs dst:Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs -> ~YgNE head s msg ->YF s ev ->Yz8 s ev msg bs.
Proof.
intros To End Same Active.
destruct(YgNF head s msg Same)as(Ptr&Field).
exists msg,dst;refine(conj(Ptr ev Active)(conj(eq_trans Field To)(conj _(or_introl eq_refl)))).
left;lia.
Qed.
End QbXZ.
Module QbXa.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import QqS QbXY QZ Qdr Qsd Qbi QaJ Qat QaT Qae Qkg QcU.
Import QbXZ QcF Qau Qfu Qbp Qa3 FrameIterationWork QaH QaP.
Import Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YgNJ {F}(x y:state 64 F)tx:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YgC x tx ->YgC y tx.
Proof.
intros D M B(St&Cr);split;[exact(YBQ x y tx _ D M B St)|exact(YBQ x y tx _ D M B Cr)].
Qed.
Definition YgNK {F}(x y:state 64 F)tx:Prop:=exists spec hp row stop broken, (spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\ Yn x hp/\Yl x tx(record_offset spec)=panSem.Word(Yo row) /\YaT x hp row/\ Yn y stop/\YaU y tx spec broken/\Ybl y stop broken/\ ~YeB y(Yo broken) /\~YEv y broken/\ (Yl y tx(record_offset spec)<>Yl x tx(record_offset spec) \/exists b len a,YV row b len/\YD b len a/\memory y a<>memory x a).
Lemma YgNL {F}(x y:state 64 F)tx:YgC x tx ->YgNG y tx ->memaddrs y=memaddrs x ->be y=be x ->YgNK x y tx.
Proof.
intros(St&Cr)(spec&stop&broken&Kind&End&Binding&Ready&Pop&Bad)Dom Byte.
assert(Old:Ygp x tx spec)by(destruct Kind as[->| ->];assumption).
destruct Old as(hp&row&H&Slot&Tr).
exists spec,hp,row,stop,broken;repeat first[assumption|split].
apply NNPP;intro None;apply Bad.
assert(Still:YaT y hp row).
{ refine(Yfc x y hp row Tr Dom Byte _).
intros b len a Seg Cell;apply NNPP;intro Diff;apply None;right;exists b,len,a;auto. }
assert(Same:Yl y tx(record_offset spec)=Yl x tx(record_offset spec))by(apply NNPP;intro Diff;apply None;now left).
rewrite Slot in Same.
pose proof(proj2(proj1 Binding))as Field;rewrite Same in Field;injection Field as Eq.
rewrite<-(Yba y hp stop row broken(proj1 Still)Ready Eq);exact(proj2 Still).
Qed.
Section Trace.
Context {F:Type}(head:state 64 F)(tx:word 64).
Definition YgNM(Filter:state 64 F->state 64 F->Prop)cut(C G:state 64 F->Prop):Prop:=exists x y,Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yam Yap y=true/\ cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\ YgC(dec_clock x)tx/\~YgC y tx/\YgNK(dec_clock x)y tx/\Filter(dec_clock x)y.
End Trace.
End QbXa.
Module QI5.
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
Import QbXa QqS QZ Qb9a Qwr Qaa Qab Qaj QcF Qbh QaJ QN Qau Qat QaT Qae QbE Qkg Qa0 Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Ygc {F}(s t:state 64 F)tx msg:Prop:=Yl t msg 32=Yl s msg 32/\(YgC s tx ->YgC t tx).
Lemma YhC {F}(s u t:state 64 F)tx msg:Ygc s u tx msg ->Ygc u t tx msg ->Ygc s t tx msg.
Proof. intros(A&B)(C&D);exact(conj(eq_trans C A)(fun H=>D(B H))). Qed.
Lemma YgX {F}(s t:state 64 F)tx msg:Yj t=Yj s ->Ygc s t tx msg.
Proof.
intros E;split;[exact(f_equal(fun x=>Yl x msg 32)E)|].
exact(YgNJ s t tx(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.
Definition call_mark(spec:record_table):Prop:=spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8.
Lemma YgNN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak t bs pl rows n bo arr tx log builder msg fence first ->memaddrs t=memaddrs s ->be t=be s ->Yl t msg 32=Yl s msg 32 -> (forall spec,call_mark spec ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) -> (forall spec,call_mark spec ->forall hp r,Yn s hp ->Yl s tx(record_offset spec)=Word(Yo r) ->YaT s hp r ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->Ygc s t tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)Dom Byte Field Slots Keep.
assert(Pass:forall spec,call_mark spec ->Ygp s tx spec ->Ygp t tx spec).
{ intros spec Kind(h&r&H&Slot&Tr).
pose proof(Yfc s t h r Tr Dom Byte(Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(Yba t h top r q(proj1 Post)Ready Same)as Id;subst q.
exists top,r;split;[exact Ptr|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 Post)))]. }
split;[exact Field|intros(A&B);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)B))].
Qed.
Lemma YgNO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygc s t tx msg.
Proof.
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.
pose proof(Ydo s hp h Ptr H)as Eq;subst h.
refine(YgNN s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(Ydo s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Yba s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as Id;subst q.
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YD in Cell;apply Keep;lia.
Qed.
End QI5.
Module QbXb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import finite_map.
Import Qbq QT Qfs Qc6 QQ QaS QjR Qae QbBG Qad.
Open Scope N_scope.
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation append:=(Yh guestFn_log_append).
Theorem YgNP {F}(s t:state 64 F)b hp ret:List.In b[emitter;append] ->mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(b,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy.
Proof.
intros In M Ptr Al Limit E;pose proof ProofBatch0082.QbBG.log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena&Keys).
assert(Frontier:@Yb6z(YaJ(w2n hp))F b).
{ refine(Yqo _(Yts(w2n hp))_ _ _ Arena).
exact(Yp4 YrI(@YtF(YaJ(w2n hp))F) (@YE3(YaJ(w2n hp))(Yts(w2n hp))F)ProofBatch0082.QbBG.helpers YPq(YbJn(w2n hp))). }
assert(Alignment:@Yb6z YDl F b).
{ refine(Yqo _ Ybl1 _ _ _ Arena).
exact(Yp4 YrI(@YtF YDl F) (@YE3 YDl Ybl1 F)ProofBatch0082.QbBG.helpers YPq Ybl2). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top&End&Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w&W&Alw);rewrite End in W;injection W as<-.
exists top;auto.
Qed.
End QbXb.
Module QbXc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBl QK1 Qqp Qr8 QZ QT Qag QbBk QbBn QbBm Qav Qcu Qaa Qap QaG QQ QCn Qac Qfd Qgw Qaf Qaq QJ QN SiteTracker QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
  Lemma YgNQ input ctxt s0 k en ev hp q x args b ls rt y v a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->YjJ en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->lreach emitter en q x ->YJ q(strlit "log_append")args ->QJ.entry_call x(strlit "log_append")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->memory y a=memory x a.
Proof.
intros D start M Enter Fr Ev H Hi Low Layout Trail Here E Ex.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof(Y8 _ _ _ _ Trail)as At.
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ ProofBatch0082.QbBk.mark Trail ltac:(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity))as Sites.
rewrite ProofBatch0082.QbBk.site_list in Sites;destruct Sites as[<-|[]].
pose proof(proj2 Here)as Arg;rewrite<-Arg in E;clear Arg Here args;assert(Here:YJ ProofBatch0082.QbBn.log_site(strlit "log_append")ProofBatch0082.QbBn.log_args)by(split;reflexivity).
pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbBn.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];discriminate Off. }
destruct(Yom emitter en(w2n hp)(proj1 Me)NoReset YfEO Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbBn.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbBn.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfEP input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:YjJ x ev P).
{ destruct Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yl;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold YeR,Yl;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbBn.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbBn.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/w2n ev<=w2n p).
{ intros p[->| ->];[left;lia|right;rewrite Off;lia]. }
exact(proj2(Yf78(set_locals ls(dec_clock x))y ev entry h v P Mx Fr Ptr(proj2 Bound)Band(or_intror eq_refl)Px Name Log Ex)a(or_introl eq_refl)).
Qed.
End QbXc.
Module QbXd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfV QbXc QK1 Qr8 QT QaEj QU QbBk Qap QaG QbP QpI QQ QCn Qac QdF Qaq QJ Qaj QaS Qfz QbBH QN SiteTracker QG Qae QbBD QbBE QbBF Qse Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YNM:=(Yh guestFn_emit_transfer_log).
Import finite_map.
Import lemmas.
Import Parameters.
Local Abbreviation append:=(Yh guestFn_log_append).
Import SourceSemantics.
Theorem Y1s input ctxt s0 k en t ev hp ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start YNM en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->YjJ en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->evaluate(YNM,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decl start Map Root Fr Ev H Max Low Layout Run.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Sys:YiN en(strlit "vm_system_address")).
{ apply(Yse _ _ _ _ _ Root);change(YiN s0(strlit "vm_system_address")).
exact(Y5x _ guestAst _ s0 false ltac:(discriminate)Decl ProofBatch0082.QbBk.system_word). }
assert(Floor:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y D Prev;unfold P in*;now rewrite(f_equal fst D:memory y=memory x). }
refine(Yeu5 YNM en P Same ProofBatch0082.QbBH.leaf ProofBatch0082.QbBH.allows _ _ YNM(proj1 ProofBatch0082.QbBH.log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+exact(ProofBatch0063.Qfz.Ydgi YNM en P Same(proj1 M)q Pure).
+intros x r y At Prior Ex Flow;unfold P in*;rewrite(YfAp en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(fn&K&Eq);apply bool_decide_spec in Eq;subst fn.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
destruct(YcD x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 ProofBatch0082.QbBH.log_checked)f K)Enter Ex Flow)as(value& ->).
unfold P in*;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct Enter as(vs&_&L&_);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@Yt3 _ 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+destruct Enter as(vs&_&L&_);rewrite C in L;exact(f_equal(fun m=>m a)(Ybnw vs b ls rt(dec_clock x)y value L C Ex)).
+refine(YfAu en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
+refine(YfAu en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
+assert(Mark:YfAl q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(proj2(proj2(YfAm en x(w2n hp)q(proj1 M)Floor At))Mark)as(data&D&B&High).
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite ProofBatch0082.QbBH.YbAK in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter ProofBatch0082.QbBH.encode_decl eq_refl eq_refl)as(out& -> &Ep&Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as<-.
apply(proj2(YdNy(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yy);lia)Ex));left;lia.
+exact(YgNQ input ctxt s0 k en ev hp q x args b ls rt y value a Decl Map Root Fr Ev H Max Low Layout At Here Enter Ex).
Qed.
End QbXd.
Module QbXe.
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
Import QI5 QbXb QbXd Qci QZ QT QbLL Qwr Qaa Qap QaG QQ QCn Qac QJ Qbh QN Qau Qat QG QaT Qae Qkg Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition record_word {F}(s:state 64 F)tx msg(p:word 64):Prop:=p=(msg+n2w 32)%w \/exists spec,call_mark spec/\ (p=(tx+n2w(record_offset spec))%w \/exists hp r base len,Yn s hp/\ Yl s tx(record_offset spec)=Word(Yo r) /\YaT s hp r/\ YV r base len/\YD base len p).
Lemma YgNR {F}(s:state 64 F)tx msg hp:Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->forall p,record_word s tx msg p ->w2n p+8<=w2n hp.
Proof.
intros Hp Msg Tx p[->|(spec&Kind& [->|(h&r&base&len&H&Slot&Tr&Seg&Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Ydo s hp h Hp H)as Eq;subst h.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str base len Seg)as(_&_&End).
unfold YD in Cell;lia.
Qed.
Lemma YgNS {F}(s t:state 64 F)tx msg hp stop:Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall p,record_word s tx msg p ->memory t p=memory s p) ->Ygc s t tx msg.
Proof.
intros Hp Stop Le Dom Byte Keep.
assert(Pass:forall spec,call_mark spec ->Ygp s tx spec ->Ygp t tx spec).
{ intros spec Kind(h&r&H&Slot&Tr).
pose proof(Ydo s hp h Hp H)as Eq;subst h.
exists stop,r;split;[exact Stop|split].
- unfold Yl;rewrite Keep;[exact Slot|right;exists spec;auto].
- apply(truncate_row_mono t hp stop r);[|exact Le].
apply(Yfc s t hp r Tr Dom Byte).
intros base len p Seg Cell;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,r,base,len;auto 6. }
split;[apply Keep;now left|intros(A&B);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)B))].
Qed.
Theorem YgNT input ctxt s0 k en t ev tx msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->YH ev ->YF en ev ->YgZ en -> (forall hp,Yn en hp ->w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp) ->YjJ en ev(fun p=>record_word en tx msg p \/p=(ev+n2w 88)%w) ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->YgZ t/\Ygc en t tx msg.
Proof.
intros D start M Enter Fr Ev(hp&H&Lo&Max&Al)Fit Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YgNP en t _ hp ret(or_introl eq_refl)Me H Al Max Run)as(top&Stop&Align&Le&Limit).
split;[exists top;split;[exact Stop|split;[lia|auto]]|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YgNS en t tx msg hp top H Stop Le Dom Byte).
destruct(Fit hp H)as(Msg&Tx).
intros p Watch.
refine(Y1s input ctxt s0 k en t ev hp ret p D M Enter Fr Ev H Max(YgNR en tx msg hp H Msg Tx p Watch)_ Run).
destruct Layout as(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Size&End&Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a[->| ->];apply Clear;auto.
Qed.
End QbXe.
Module QbXf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QI5 QbXe Qb9E Qb9F QZ QT QU QzU Qaa Qyg QnT QeR QQ Qab QcF Qm5 Qpl QqV QaJ QN Qau QCK Qat QsA QaT Qae QbE Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import SourceSemantics.
Local Opaque evaluate Yi.
  Lemma YgNU {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall p,record_word s tx msg p ->Yf1r s bs tx msg old fresh warm p.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)p[->|(spec&Kind& [->|(h&r&b&len&Ptr&Slot&Tr&Seg&Cell)])].
- right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YD;destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q I))as Ready.
pose proof(Yba s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;refine(conj I(conj _(conj Seg Cell))).
right;right;exists(record_offset spec);split;[destruct Kind as[->| ->];cbn;tauto|exact Slot].
Qed.
Theorem YgNV {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en -> ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/YgF prior tab) ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->Ygc w fin tx msg.
Proof.
intros(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame M Tr T K Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yl in Tr;rewrite Mem in Tr.
destruct(Yf1x w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv Tr)as(r&Addr&Ready&Apart).
assert(Rs:Ybl en hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T.
assert(Keep:forall a,Yf1r w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite<-Mem.
destruct(Yf1y w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&R&Low&Sz&End&C).
destruct Run as[Del|(value&V&SetRun)].
- apply(Ywu en fin r hp rv Rs(proj1 M)T Del).
intros(c&k&Hit&Cont);pose proof(Apart b len c k R Hit);unfold YU,YD in*;lia.
- apply(YJv en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(YfV _ r)Apart b len R)C)))). }
assert(Words:forall a,record_word w tx msg a ->memory fin a=memory w a).
{ intros a A;exact(Keep a(YgNU w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a A)). }
destruct Run as[Del|(value&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
assert(P:Yn fin hp)by(unfold Yn;rewrite(QqV.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(YgNS w fin tx msg hp hp H P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Words).
- destruct(evaluate_invariants _ _ _ _ SetRun)as(D&_&B&_).
destruct(YqA en fin hp rv M Hen Al Lim SetRun)as(_&top&P&_&Span).
exact(YgNS w fin tx msg hp top H P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Words).
Qed.
End QbXf.
Module QbXg.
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
Import QaD QI5 Qb95 Qb99 Qb55 Qno QA1 Qb9G QbXf QbZ Qup Qb92 Qb9D Qb90 Qas QZ QT Qa4 QU Qb51 QaE Qd0 Qx2 QnT QQ Qab QtD QPi Qm5 QDU Qks QjJ QqV QaR QN Qau QjR Qdu Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YgNW(x ep e last:state 64 F):mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj e=Yj x ->witer journal_guard journal_body e last ->Yj ep=Yj last -> (G ep/\Ycb x ep bs tx msg fence first) /\Yk4 x ep/\Yr0 x ep bs tx msg/\Ygc x ep tx msg/\YLa x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Fe W Fl.
enough(End:(G last/\Ycb x last bs tx msg fence first) /\Yk4 x last/\Yr0 x last bs tx msg/\Ygc x last tx msg/\YLa x last log).
{ destruct End as((Gt&Pres) &Prot&R&Words&Pass).
exact(conj(conj(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last ep Fl Gt)(Yfr x last ep bs tx msg fence first Pres(Ya0 last ep bs tx msg fence first Fl)))(conj(YpL x last ep Prot(Ynq last ep Fl)) (conj(YBX x last ep bs tx msg R(YAX last ep bs tx msg Fl))(conj(YhC x last ep tx msg Words(YgX last ep tx msg Fl))(YesH x last ep log Fl Pass))))). }
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yj e));rewrite Fe;exact M).
destruct(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)as(prior& (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv) &Floor).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last/\(G last/\Ycb x last bs tx msg fence first) /\Yk4 x last/\Yr0 x last bs tx msg/\Ygc x last tx msg/\YLa x last log)by exact(proj2 Post).
pose proof(Ynq x e Fe)as Pe.
pose proof(YAX x e bs tx msg Fe)as Re.
pose proof(Ya0 x e bs tx msg fence first Fe)as PeR.
pose proof(YgX x e tx msg Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw& (Gw&Pres) &Pw&Rw&KeepW&PassW).
pose proof(Yes5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets&_).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfU journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YI _ _ _ _ B Mw)|].
destruct(Yapn w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJr(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhU log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhU log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Ycz;[exact FrEn|].
eapply YwU;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yf22 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(YesH x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW&Keep).
destruct Target as(h&rr&Hh&Addr&Row&Zone&_).
pose proof(proj1(proj1 Gx))as(h0&os&fs&ws&P0&_&Lim0&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw&Hw&Lhw&_).
assert(Hen:Yn en hw).
{ unfold Yn;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yn in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1&os1&fs1&ws1&P1&_&_&_&TxEnd&FM&MF&FH&_).
assert(h1=h)by(unfold Yn in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(YesG w en fin log b len extra tab count h rr key rv GrW Lo Sz ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K ltac:(destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right];exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]))as(GrF&Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
refine(YhC x w u tx msg KeepW _).
refine(YhC w fin u tx msg _(YgX fin u tx msg FrU)).
refine(YgNV w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv LiveW FrEn Men _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
refine(YBX x fin u bs tx msg _(YAX fin u bs tx msg FrU)).
apply(YBX x w fin bs tx msg Rw);intro R.
refine(Yf20 w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv LiveW FrEn Men R _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
refine(YpL x fin u _(Ynq fin u FrU)).
apply(YpL x en fin).
- apply(YpL x w en Pw).
refine(YpL w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ynq _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&P&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h&rr&Hh&Addr&Row&_).
pose proof(proj1(proj1 Gen))as(h0&os&fs&ws&P0&_&Lim&_).
assert(h=h0)by(unfold Yn in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&P&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YIQ low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(Ywu en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(Yjz en h rr c len Row Seg);unfold YD in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
exact(YOh en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin/\Ycb en fin bs tx msg fence first).
{ split;[exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u FrU(proj1 End))|].
apply(Yfr x w u bs tx msg fence first Pres).
apply(Yfr w en u bs tx msg fence first(Yf1K w en bs tx msg fence first count FrEn)).
exact(Yfr en fin u bs tx msg fence first(proj2 End)(Ya0 fin u bs tx msg fence first FrU)). }
pose proof(YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At&Eval)|(At&Eval&Value)].
+destruct Target as(h&r0&Hp&Addr&Row&_& [(off&Ioff&Slot)|(Reg&Width&High)]).
*destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf1D head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(Yf1U en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
*exact(Yf1Y head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
pose proof Target as(h&r0&Hp&Addr&Row&Zone& [TxSlot|(Reg&Width&High)]).
*destruct TxSlot as(off&Ioff&Slot).
destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf1p head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Yf1V en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
*exact(Yf1h head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End QbXg.
Module QbXh.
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
Import QI5 QbXg Qb55 Qno QA1 QbZ Qup Qas QZ Que QT QU QXI QD7 QjO QUD QaE QnT QQ QaC QJ Qab QjJ QN QCo Qak QaA.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YgNX {F} root(start s t:state 64 F)child:reached root start YcH s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->Yl s child 160<>panSem.Word(n2w 0) ->evaluate(YcH,s)=(None,t) ->exists(x u:state 64 F),reached root start Y1u x/\Yj x=Yj s/\ evaluate(Y1u,x)=(None,u) /\Yj t=Yj u.
Proof.
intros Site Kind Kid Flag Run;destruct failed_prefix_shape as(Sel&Snap&Err).
rewrite Sel in Run,Site.
assert(G:eval s YWV=Some(ValWord(n2w 1)))by(unfold YWV;cbn[eval];rewrite Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ s _ G))as At.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;change(evaluate(YbOd,s)=(None,t))in Run.
rewrite Snap in Run,At;destruct(Yd3 _ _ _ _ _ _ Run)as(snap&u&Read&B& ->).
set(x:=set_var(strlit "csnap")snap s)in*.
assert(Sh:One=shape_of snap).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(bool_decide _)eqn:SH;[exact(proj1(bool_decide_spec _)SH)|discriminate Run]. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s snap Read Sh))as Choice.
fold x in Choice;rewrite Err in B,Choice.
set(g:=Cmp Equal(YlN 160)(panLang.Const(n2w 0)):exp 64)in*.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
assert(R:exists err,eval x(YlN 160)=Some(ValWord err)).
{ unfold g in B;cbn[eval]in B;destruct(eval x(YlN 160))as[[[w]| | ]|];try discriminate B;eexists;reflexivity. }
destruct R as(err&R).
assert(Kx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid).
pose proof(YlY _ _ _ _(QU.Ybj x _ _(n2w 160)Kx)R)as V.
assert(NZ:err<>n2w 0)by(intro Z;subst;exact(Flag V)).
assert(Test:eval x g=Some(ValWord(n2w 0)))by(unfold g;cbn[eval];rewrite R;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Test in B;exists x,u;split;[exact(YbOA _ _ _ _ _ _ Choice Test)|repeat split;try exact B].
Qed.
Lemma YgNY {F} (s t:state 64 F)child:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->Yl s child 160<>panSem.Word(n2w 0) ->evaluate(YcH,s)=(None,t) ->exists e w,Yj e=Yj s/\witer journal_guard journal_body e w/\Yj t=Yj w.
Proof.
intros M Kind Ch Fail Run.
destruct(YgNX _ s s t child(reached_root _ _)Kind Ch Fail Run)as(x&u&At&Fe&Body&End).
destruct(YbP _ _ _ _ _ Body Logic.I)as(vs&b&ls&rt&rv&z&_&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(eq_trans(f_equal(@code _ _)Fe) (proj1 M))Fn L)as ->.
destruct(Y6t _ _ _ B)as(w&W&_& ->).
exists(set_locals ls(dec_clock x)),w;split;[|split;[exact W|]].
- exact Fe.
- exact End.
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YgNZ(x ep:state 64 F)child:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Ya x(strlit "kind")(n2w 2) ->Ya x(strlit "child")child ->Yl x child 160<>panSem.Word(n2w 0) ->evaluate(YcH,x)=(None,ep) -> (G ep/\Ycb x ep bs tx msg fence first) /\Yk4 x ep/\Yr0 x ep bs tx msg/\Ygc x ep tx msg/\YLa x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord K Ch Fail Run.
destruct(YgNY x ep child M K Ch Fail Run)as(e&w&E&W&T).
exact(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep e w M Gx Lx Fit Before After Low Ord E W T).
Qed.
End Restore.
End QbXh.
Module QkE.
Import Lia.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf QY Qa3 Qb7 QaP Qab QU.
Import Qap Qaa Qac FrameIterationWork.
Import Parameters.
Import Qbp QaX QTt Qcs Qbw QfH QEl Qdz QjI QGb Qef QlR Qag Qcu QnF QjO QkX.
Import SourceSemantics.
Import QkX Qcy Qb6 Qah Qaw Qai.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqI QlR QfH Qcs Qdz QkX QG QaX QJ Qaf Qac QQ QN QT FrameIterationWork QU QZ Qad Qab Qaa Qbw Qbp Qb7 QaP Qa3 QbP Qah QnF Qag Qcu QjI QY QaH.
Import Qbu Qa2 Qap QaG Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjI Qaa Qab QQ QZ Qah QT QN QJ Qac QY Qaf Qad Qdz QcK.
Import Qb6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai Qcy QJ Qaf QY Qah Qaw Qa3 FrameIterationWork Qb7 Qbp QfH Qcs QlR Qgf Qdz QkX Qbw Qow Qkz Qab QQ Qac QN QT QaX Qcu QaH QaI QZ QU QaG QaP Qag.
Import alignment.
Import Qap Qbv Qaa Qad Qyz QgV QbP Qwd.
Import Qcy Qai Qb6.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QN QT QJ Qat.
Import alignment.
Import QQ Qad Qaa QaQ Qac Qa9 Qab Qag.
Import QaZ ProtectedGlobal.
Import Qaf.
Import QY Qbv Qap QGb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal Qad QY.
Import Qac Qaf.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qah QaI QbP Qef Qai QgV Qow QiB QJZ QLT QLE QbX QtK Qcu QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv Qaw QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QaT Qat QMa QaM Qbw QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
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
Import QnC.
Import QN QQ SiteTracker QJ QU QiN Qad Qbe QbX QjJ Qkm Qe0 QC5 Qaa Qqb.
Import alignment.
Import Qwr Qqf QD2 Qbv Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab Qat Qag QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY QUD Qaa Qdz.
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
Import Qas QT QUD Qb51 QQ QN QaT Qup Qab QjJ QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import Qup Qaa Qap Qbv Qad.
Import alignment.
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
Import Qwr QN Qat Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QY Qbw QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw QZ QU Qaa Qac QhI QaI Qbw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import Qhl ProtectedGlobal Qag.
Import Qap Qbv QaT QjI.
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
Import QbXg QA1 Qup Qas QZ QT QU QjO QUD QQ QJ Qab QjJ QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf QY Qa3 Qb7 QaP Qab QU.
Import Qap Qaa Qac FrameIterationWork.
Import Parameters.
Import Qbp QaX QTt Qcs Qbw QfH QEl Qdz QjI QGb Qef QlR Qag Qcu QnF QjO QkX.
Import SourceSemantics.
Import QkX Qah Qaw.
Import QUD QbXh Qcy Qai Qb6 QsN Qge QZ.
Import Qia.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YgNa {F}(mid ep:state 64 F)child:mapped mid ->YBh mid child ->Y74 mid child ->evaluate(epilogue_call,mid)=(None,ep) ->YBh ep child/\(forall a,w2n Yy<=w2n a ->memory ep a=memory mid a) /\Y74 ep child.
Proof.
intros M Seed Data Run;destruct(Y9Y mid ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- split;[exact(YV1 mid ep child(f_equal(@memory _ _)Fr)(f_equal(@memaddrs _ _)Fr)(f_equal(@be _ _)Fr)Seed)|].
split;[intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fr)|exact(Yf2q mid ep child Fr Data)].
- assert(Me:mapped e)by(change(mapped(Yj e));rewrite Fe;exact M).
destruct(Yf2r e w child Me(Yf2q mid e child Fe Data) (YV1 mid e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R&High&Dw).
split;[exact(YV1 w ep child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
split;[|exact(Yf2q w ep child Fw Dw)].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.
  Theorem YgNb input ctxt s0 k cut fin child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start cut ->reached QG.entry_call start Qcs.finish_body fin ->cut<=clock fin ->YF fin child ->YBh fin child/\(Yl fin child 160<>panSem.Word(n2w 0) ->Y74 fin child).
Proof.
intros D start(Live&Data&_)Fin Cut Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
assert(Loop:reached driver head Yce pre).
{ clear - Prefix;induction Prefix as[|x y P' IH Enter I];[apply Yaxn|].
destruct(Yfo x Enter)as(w&G&Nz&Cl);eapply reached_child;[exact IH|apply(while_next_run _ _ _ w None y G Nz Cl I(or_introl eq_refl))]. }
assert(Late:cut+1<=clock pre).
{ destruct(Yfo pre On)as(w&G&Nz&Tick).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge))as T;change(clock fin<=clock pre-1)in T;lia. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Head Loop))as Mp.
assert(Mi:mapped(dec_clock pre))by exact Mp.
destruct(YdDY _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Mid;exact Mi).
assert(Ev:YF(dec_clock pre)child).
{ unfold YF in*;change(FLOOKUP(globals(Yj fin))(strlit "ev")=Some(ValWord child))in Active.
rewrite Fs,End in Active;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Active.
rewrite(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run)in Active.
change(FLOOKUP(globals(Yj mid))(strlit "ev")=Some(ValWord child))in Active;rewrite Mid in Active;exact Active. }
pose proof(Live head pre child Head Prefix On Late Ev)as Seed.
assert(Move:Y74(dec_clock pre)child ->YBh fin child/\Y74 fin child).
{ intros L.
assert(S:YBh mid child)by exact(YV1(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
destruct(YgNa mid ep child Mm S(Yf2q _ _ child Mid L)Run)as(R&_&Le).
pose proof(eq_trans Fs End)as E.
exact(conj(YV1 ep fin child(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)R)(Yf2q ep fin child E Le)). }
pose proof(Data head pre site fin child Head Prefix On Late Route Fs Fin Ev)as Give.
destruct(classic(Y0V(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdDZ _ _ _(proj1 Mi)Route Fs Clean)as E.
split;[exact(YV1(dec_clock pre)fin child(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Seed)|].
intros Fail;change(Yl(Yj fin)child 160<>panSem.Word(n2w 0))in Fail;rewrite E in Fail.
exact(proj2(Move(Give(or_intror Fail)))).
- destruct(Move(Give(or_introl Dirty)))as(R&L);exact(conj R(fun _=>L)).
Qed.
  Theorem YgNc {F}(fin ready mid:state 64 F)child:mapped ready ->Yj ready=Yj fin ->Ya ready(strlit "kind")(n2w 2) ->Ya ready(strlit "child")child ->Yl ready child 160<>panSem.Word(n2w 0) ->YBh ready child -> (Yl fin child 160<>panSem.Word(n2w 0) ->Y74 fin child) ->evaluate(YcH,ready)=(None,mid) ->YBh mid child/\forall a,w2n Yy<=w2n a ->memory mid a=memory ready a.
Proof.
intros M Frame Kind Ch Fail Seed Data Run.
assert(L:Y74 ready child).
{ apply(Yf2q fin ready child Frame);apply Data.
change(Yl(Yj fin)child 160<>panSem.Word(n2w 0));rewrite<-Frame;exact Fail. }
destruct(YgNY ready mid child M Kind Ch Fail Run)as(e&w&Fe&W&Fw).
assert(Me:mapped e)by(change(mapped(Yj e));rewrite Fe;exact M).
destruct(Yf2r e w child Me(Yf2q ready e child Fe L) (YV1 ready e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R&High&_).
split;[exact(YV1 w mid child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.
Lemma YgNd input ctxt s0 k cut head pre site fin rec off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut+1<=clock pre ->reached QG.entry_call start YR(dec_clock pre) ->follows_route YwE YR(dec_clock pre)YmH site ->child_run YmH site Qcs.finish_body fin ->FLOOKUP(globals pre)(strlit "cur_cont")=Some(ValWord rec) ->~Y0V(dec_clock pre) -> (FLOOKUP(globals pre)(strlit "journal_n")<>Some(ValWord(n2w 0)) ->w2n Yy<=w2n(rec+n2w off)%w) ->Yl fin rec off=Yl(dec_clock pre)rec off.
Proof.
intros D start(Live&Restore&_)H P On Late At Route Edge Cur Dirty High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YdDY _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Mid;exact Mi).
assert(Fin:Yj fin=Yj site)by(inversion Edge;reflexivity).
change(Yl(Yj fin)rec off=Yl(Yj(dec_clock pre))rec off);rewrite Fin,End,<-Mid.
change(memory ep(rec+n2w off)%w=memory mid(rec+n2w off)%w).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
- pose proof(YdxV mid ep(proj1 Mm)Zero Run)as Eq.
change(Yl(Yj ep)rec off=Yl(Yj mid)rec off);now rewrite Eq.
- destruct(Ye8 input ctxt s0 k QG.entry_call YR(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(YdxW _ _ _ Route Step)as AtMid.
assert(F:YF fin child).
{ unfold YF;change(FLOOKUP(globals(Yj fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yj mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YBh mid child)by exact(YV1(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
apply(proj1(proj2(YgNa mid ep child Mm S(Yf2q _ _ child Mid(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))).
apply High.
intros J;apply Populated;change(FLOOKUP(globals(Yj mid))(strlit "journal_n")=Some(ValWord(n2w 0)));now rewrite Mid.
Qed.
Theorem YgNe input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->Ydyw start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Qcs.finish_body fin ->lower<=clock fin ->exists ev rec,YF fin ev/\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\ Y2n(load_table(memory fin)rec 48)(load_table(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdDM start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yce pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply Yaxn|].
destruct(Yfo a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(Yfo pre On)as(w&G&Nz&Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Inside.
pose proof(Yas _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YN _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(YdyO _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(YdyP _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yl fin rec off=Yl pre rec off).
{ intros off Small;destruct(classic(Y0V(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdDZ(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yl(Yj fin)rec off=Yl(Yj(dec_clock pre))rec off);now rewrite E.
- apply(YgNd input ctxt s0 k lower head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YZc _ _ _ C Site CurFin)as(kind&Kind&NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold load_table in*;change(Y2n(theWord(Yl fin rec 48))(theWord(Yl fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
  Theorem YgNf input ctxt s0 k cut fin ready mid child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start cut ->reached QG.entry_call start Qcs.finish_body fin ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->YH child ->reached Qcs.finish_body fin YcH ready ->Yj ready=Yj fin ->Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->evaluate(YcH,ready)=(None,mid) ->cut<=clock mid ->Yf2l ready mid rec child.
Proof.
intros D start Inputs Fin Active Cur LowRec Fc Stage Frame Ch Kind Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yas _ _ _ _ Stage)as T2.
destruct(YgNb input ctxt s0 k cut fin child D Inputs Fin ltac:(lia)Active)as(R&Data).
pose proof(YV1 fin ready child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
destruct(classic(Yl ready child 160=panSem.Word(n2w 0)))as[Clean|Failed].
- exact(proj2(proj2 Inputs)fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time).
- destruct(YgNc fin ready mid child(path_mapped _ _ _ _ M Visit)Frame Kind Ch Failed Seed Data Run)as(Rm&High).
split;[exact Rm|split].
+intros a Up _;apply High;change(w2n Yy)with scratchStart;lia.
+assert(W:forall i,List.In i[64;192] ->memory mid(child+n2w i)%w=memory ready(child+n2w i)%w); [|unfold spendable,Ybw,Yl;rewrite !W by(cbn;tauto);lia].
intros i I;apply High;change(w2n Yy)with scratchStart;pose proof Fc as(L&Roof&_);change(w2n child+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.
Theorem YgNg input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->(forall fin child,reached QG.entry_call start Qcs.finish_body fin ->YF fin child ->YH child) -> (forall fin,reached QG.entry_call start Qcs.finish_body fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec) ->Yf7 start 0 ->Yd6H start.
Proof.
intros D start Sites Records Cursors Inputs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
destruct(Yfa start M(Qaw.Yaa _ _ _ D)(Yfb _ C Sites))as(U&P).
apply(YdDD start C);intros s child At Ch.
destruct(YdDX start s child C At Ch)as(head&pre&site&fin&ready&mid&Head&Prefix&On&Route&Fs&Fin&Active&Stage&Frame&Child&Run&Mem&Dom&Byte).
destruct(YgNb input ctxt s0 k 0 fin child D Inputs Fin(N.le_0_l _)Active)as(R&Data).
pose proof(YV1 fin ready child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
apply(YV1 mid s child Mem Dom Byte).
destruct(classic(Ya ready(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdDa ready mid Other Run)].
pose proof(reached_trans _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(Records fin child Fin Active)as Fr.
destruct(Cursors fin Fin)as(rec&Cur&LowRec).
exact(proj1(YgNf input ctxt s0 k 0 fin ready mid child rec D Inputs Fin Active Cur LowRec Fr Stage Frame Child Kind Run(N.le_0_l _))).
Qed.
End QkE.
Module Q9n.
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
Import QaO.
Import asm.
Import Qam QaK Qap Qbe Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt Qav QG Qlc QY QiZ QCF Quj Qag QAR QaI.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qae QnG QbY Qac QII QaO QU Qam Qda.
Import QaXW QUi Qiw QaA QbN Qa4 QaK QaX Qar Qb9 QQw.
Import alignment.
  Theorem YgNh {F}(s pub:state 64 F)hp fp sp x:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->follows_route allocation_route Yaq s YuL pub ->w2n x+8<=w2n hp ->memory pub x=memory s x/\FLOOKUP(globals pub)(strlit "bo")=Some(ValWord hp) /\ exists top,Yn pub top/\w2n hp+88<=w2n top<=w2n Yy.
Proof.
intros Ms P O Route Low.
destruct Route as(q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
assert(Alloc:evaluate(Yup,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yq9,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a hp fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(Ma:memory a=memory s).
{ clear Ea Eb Clear Bo Pa Oa Gap.
unfold Yup in Alloc;rewrite evaluate_eqn in Alloc;cbn[evaluate_body eval extra.OPT_MMAP]in Alloc.
rewrite(proj1 Ms)in Alloc;cbn[option.OPTION_BIND]in Alloc;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate Alloc|];rewrite fix_clock_evaluate in Alloc.
destruct(evaluate(pc,_))as[[r|]z]eqn:Bd;[destruct r|];try discriminate Alloc.
destruct(negb _);[discriminate Alloc|];destruct(is_valid_value _ _ _ _);[injection Alloc as<-|discriminate Alloc].
destruct(YAE _ _ _ _(dec_clock s)z hp fp sp _(proj1 Ms)P O L Bd)as(_&_&_&_&Mem).
exact Mem. }
pose proof(YI _ _ _ _ Alloc Ms)as Ma'.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
assert(Room:w2n hp+88<=dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 88)));lia).
assert(G:globals b=globals a)by(apply(Ycpb a b hp(proj1 Ma')Bo);[exact Al|exact Room|exact Clear]).
assert(Mb':forall y,w2n y+8<=w2n hp ->memory b y=memory a y).
{ intros y Y;destruct(YbP _ _ _ _ _ Clear Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Bo in Args;injection Args as<-.
destruct(Y9D a mid 88 hp p ls sh ret ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma')Look Al Room Body)as(_&Keep).
apply Keep;left;lia. }
set(array:=Yac hp(n2w 88))in*.
assert(Pb:YaH b array fp sp)by(unfold YaH;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Clear Ma')).
destruct(Ymq[seq_second]Ycpc _ _ _ _ _ YuL b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(YcpS b vs Args)as(n&Ntx& ->);set(top:=Yac array(YI0 n)).
rewrite(proj1 Mb)in L;destruct(YAE _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp)).
{ rewrite(Qa4.YbM(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(YcpR,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbT bound d _(loc "txs")_ array(YdQ bound _ _ 24 Gb)V Wrote)as(D&Value&Keep).
destruct(Ybr _ _ _ _ Wrote)as(Ld&Gd).
split;[|split;[rewrite Gd;exact Gb|exists top;split;[unfold Yn;rewrite Gd;exact(proj1 Pm)|split;[unfold top;lia|exact(proj1(proj2 Om))]]]].
rewrite Keep;[|intro E;rewrite E in Low;rewrite Yq in Low by(pose proof(w2n_lt array);lia);lia].
change(memory mid x=memory s x);rewrite Mem;change(memory b x=memory s x);rewrite Mb' by exact Low;rewrite Ma;reflexivity.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QQ QT QJ QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QaO.
Import asm.
Import Qam QaK Qap Qbe Qa7 Qaa QgM.
Import Parameters.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QY QiZ QCF Quj QAR QaI.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qae Qb9 QnG QbY QaXW Qac QaX QbN QII QaK QaO QU Qam Qa4 Qda Qiw QQw Qqw QaYF QaQ QeT Qag QgG Qaa Qbw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qam Qae QN QT QU QQ Qac QG QJ QaA Qar.
Import extra.
Import QcT Qav QbY Qdk Qda QaB QQw QaX QnG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qam Qae QN QT QU QQ Qac QG QJ QaA Qar.
Import lemmas.
Import QPM QbY QnG QaI QaP QII QbN QQw QaQ Qaa Qad QaX Qb9.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG Qav.
Import words.
Import Qdc Qb9 QgG Qcc Qai QaXW Qar Qad QQ Qav Qac QbN QaI QiZ QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Import QnG QII QaK Qam Qag QaYF QY QaB Qaa QaO QaA Qaha QaXX QaXY QaQ Qqw Qcc.
Local Opaque evaluate Yi guestAst.
Lemma YgNi {F}(p q:prog 64)(s t:state 64 F):descend declaration_tail p=Some q ->child_run p s q t ->memory t=memory s/\globals t=globals s.
Proof. intros Dq Run;destruct Run;cbn[descend]in Dq;try discriminate;split;reflexivity. Qed.
  Theorem YgNj {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yjs en ->exists u,reached QG.entry_call start YpB u/\reached YpB u Yjs en/\ globals en=globals u/\memory en=memory u.
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygm Ycpm Ymx Ycpn Decl Parents QG.entry_call start en Yjs(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) &E)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaR Ycpo(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycpp p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[eapply reached_child;[apply reached_root|exact Edge]|subst en;split;reflexivity]].
Qed.
Example block_environment_checked:forallb(Qag.entry_ok(strlit "be")Yoq)(functions guestAst)=true/\ keeps_key(strlit "be")Yoq Yjs=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YYp {F}(start b:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YlK b ->lower<=clock b ->exists before,reached QG.entry_call start YpB before/\reached YpB before YlK b/\ FLOOKUP(globals b)(strlit "be")=FLOOKUP(globals before)(strlit "be") /\ forall x hp,Yn before hp ->w2n x+8<=w2n hp ->memory b x=memory before x/\FLOOKUP(globals b)(strlit "bo")=Some(ValWord hp).
Proof.
intros M B U P At Cut.
destruct array_to_beacon_checked as(Route&Scan).
destruct(YeX _ _ _ _ start b Route(proj1 M)At)as(pub&Pub&Path1).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(YdD _ _ _ _ _ Path1)as R1.
pose proof(Yas _ _ _ _ R1)as T1.
destruct(YeX _ _ _ _ start pub block_array_path(proj1 M)Pub)as(s&Rs&Path2).
pose proof(YdD _ _ _ _ _ Path2)as R2;pose proof(Yas _ _ _ _ R2)as T2.
assert(Arenas:YZ s).
{ refine(Yld YiI start s Yaq lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B U P eq_refl Rs _).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- lia. }
destruct Arenas as(hs&fs&ss&Ps&Os).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YeX _ _ _ _ start s(proj1 count_read_path) (proj1 M)Rs)as(e0&Re&Path3).
pose proof(YdD _ _ _ _ _ Path3)as R3.
assert(Me:memory s=memory e0/\globals s=globals e0).
{ destruct Path3 as(q1&u1&D1&E1&q2&u2&D2&E2& -> & ->).
destruct(YgNi _ _ _ _ D1 E1)as(Ma&Ga);destruct(YgNi _ _ _ _ D2 E2)as(Mb&Gb).
split;congruence. }
destruct(YgNj start e0 M Re)as(before&Rb&Edge&Gb&Mb).
exists before;split;[exact Rb|split;[exact(reached_trans _ _ _ _ _ _ Edge(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2 R1)))|split]].
{ rewrite(proj2(Yaf _ _(proj1 block_environment_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Re)) (proj2 block_environment_checked) (reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2 R1)))),Gb;reflexivity. }
intros x hp Hp Low.
assert(Eh:hs=hp).
{ unfold Yn in Hp;pose proof(proj1 Ps)as H;rewrite(proj2 Me),Gb,Hp in H;injection H as ->;reflexivity. }
subst hs.
destruct(YgNh s pub hp fs ss x Ms Ps Os Path2 Low)as(Kpub&Bo&top&Top&Fit).
set(fr:=Yjx x(memory pub x)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n hp+32)by(intros a ->;lia).
assert(Ready:YdX5 pub hp(w2n hp+88)fr).
{ split;[exact Bo|split;[exists top;split;[exact Top|lia]|reflexivity]]. }
destruct(YdXP _ pub b hp fr Mp Own Ready(YtS _ _ _ _ _ pub b Route Scan(proj1 Mp)Path1))as(Bb&_&Cell).
split;[|exact Bb].
change(memory b x=memory pub x)in Cell;rewrite Cell,Kpub,(proj1 Me),Mb;reflexivity.
Qed.
End Q9n.
Module QbXi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX QZ Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR Qep QaGU Qdd.
Lemma YgNk {F}(start st:state 64 F):code start=Yi ->reached QG.entry_call start YbyJ st ->exists en si pl raw,reached QG.entry_call start YgG en/\Ya en(strlit "si")si/\Yl en si 0=panSem.Word pl/\Yl en pl 0=panSem.Word raw/\Ya st(strlit "raw")raw.
Proof.
intros Code At;destruct raw_header_route as(U&Frame&U2&F2).
destruct(YeX _ _ _ _ _ _ U2 Code At)as(atbyte&Byte&q&after& [= <-] &Edge&Rem).
destruct(YeX _ _ _ _ _ _ U Code Byte)as(en&Site&a1&u& [= <-] &E1&a2&v& [= <-] &E2&Tail).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(YgT _ _ _ V)as(pl& ->);destruct(YMg en(strlit "si")0 pl V)as(si&Si&Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(YgT _ _ _ V)as(raw& ->);destruct(YMg _(strlit "pl")0 raw V)as(pl2&Pl&Raw)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as<-.
exists en,si,pl,raw;split;[exact Site|split;[exact Si|split;[exact Object|split;[exact Raw|]]]].
inversion Edge;subst;lazymatch goal with E:evaluate(Yb9U,atbyte)=(None,?st2)|-_=>unfold Ya;rewrite(YnB YbyM YbyI byte_tail YbyJ(strlit "raw")st2 st(proj2 U2)F2(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ Code _ _ Byte))Rem),(Yb9Z _ _ _ _ E)end.
lazymatch type of Tail with follows_route _ _ ?bound _ _=>rewrite(YnB YbyL YbyN YbyK(Seq Yb9U byte_tail) (strlit "raw")bound atbyte(proj2(proj2 U))Frame(YN _ _ Code _ _ Site)Tail);apply YaS end.
Qed.
End QbXi.
Module QbXj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiZ QaOC QdS QeS Qqp QT QU Qbw Qs5 Qre Qav Qb1N Qb1M Qaa QaO QaK QbI Qc0 QhR Qce QdD QbH Qeq Qdc QaI Qi3 QeT QaX QbN QaM QQ QadA Qdy Qax Qe3 Qac Qai Qcc QaGU QbXi Qep Qf7 QvK Qaf Qaq QJ QY QN QdV SiteTracker QG QS2 Qae Qdh Qak QTd QaA Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition hinv {F}(s:state 64 F)(hv:word 64)(V:word 64->word_lab 64):=mapped s/\Ya s(strlit "h")hv/\ (exists hp,Yn s hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yy) /\ forall x,w2n hv+24<=w2n x ->w2n x+8<=w2n hv+40 ->memory s x=V x.
Lemma YgNl {F}(s t:state 64 F)hv V hp:hinv s hv V ->mapped t ->Ya t(strlit "h")hv ->Yn t hp ->w2n hv+40<=w2n hp ->w2n hp<=w2n Yy -> (forall x,w2n x+8<=w2n hv+40 ->memory t x=memory s x) ->hinv t hv V.
Proof.
intros(_&_&_&W)Mt Ht P Lo Hi K;split;[exact Mt|split;[exact Ht|split;[exists hp;auto|]]].
intros x A B;rewrite K by lia;exact(W x A B).
Qed.
Definition YgNm(a:exp 64):=match YAp(strlit "h")a with Some off=>(40<=?off)&&(off<=?4096)|None=>false end.
Lemma YgNn {F} mk g(t s:state 64 F)a e q hv V:mk(Seq(panLang.Store a e)q)=false ->caller_path mk g t(Seq(panLang.Store a e)q)s ->hinv s hv V ->YgNm a=true ->exists s',caller_path mk g t q s' /\hinv s' hv V/\locals s'=locals s.
Proof.
intros Nm Path I Ok;unfold YgNm in Ok;destruct(YAp _ a)as[off|]eqn:Off;[|discriminate Ok].
apply andb_true_iff in Ok as(R1&R2);apply N.leb_le in R1;apply N.leb_le in R2;assert(Rg:40<=off<=4096)by lia;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
destruct(YvU _ _ _ _ _ _ Nm Path)as(s' &E&P').
destruct(Ybr _ _ _ _ E)as(L&G).
exists s';split;[exact P'|split;[|exact L]].
pose proof(YaeY _ _ _ s hv Off H)as A.
assert(Ad:w2n(hv+n2w off)%w=w2n hv+off)by(apply Yq;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(YgNl s s' hv V hp I(YI _ _ _ _ E M)); [unfold Ya;rewrite L;exact H|unfold Yn;rewrite G;exact Hp|lia|lia|].
intros x X;exact(YtE s s' a e(hv+n2w off)%w(w2n hv+40)M A ltac:(lia)E x ltac:(lia)).
Qed.
Lemma YgNo {F} mk g(t s:state 64 F)k sh e q hv V:mk(Dec k sh e q)=false ->caller_path mk g t(Dec k sh e q)s ->hinv s hv V ->k<>strlit "h" ->exists s',caller_path mk g t q s' /\hinv s' hv V/\forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
assert(Step:exists v,caller_path mk g t q(set_var k v s))by(inversion Path;subst;try congruence;eauto).
destruct Step as(v&P').
exists(set_var k v s);split;[exact P'|split;[|intros y Y;exact(Yhx _ _ _ _(fun Q=>Y(eq_sym Q)))]].
apply(YgNl s(set_var k v s)hv V hp I M);[unfold Ya;rewrite Yhx by exact Nk;exact H|exact Hp|lia|lia|intros;reflexivity].
Qed.
Lemma YgNp {F} mk g(t s:state 64 F)c eid ex q hv V:mk(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)=false ->caller_path mk g t(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)s ->hinv s hv V ->exists s',caller_path mk g t q s' /\hinv s' hv V/\locals s'=locals s.
Proof.
intros Nm Path I.
destruct(YvU _ _ _ _ _ _ Nm Path)as(s' &E&P').
exists s';split;[exact P'|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[vv|];[|discriminate E].
destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact(conj I eq_refl).
Qed.
Lemma YgNq {F} mk g(t s:state 64 F)k sh f args q hv V:mk(DecCall k sh f args q)=false ->caller_path mk g t(DecCall k sh f args q)s ->hinv s hv V ->k<>strlit "h" ->f=strlit "alloc" \/f=strlit "block_rlp_length" ->exists s' hp,caller_path mk g t q s' /\hinv s' hv V/\(f=strlit "alloc" ->Ya s' k hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yy) /\ forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk Ff;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
destruct(YSE _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&Ent&Run&Edge&P').
eexists _,hp;split;[exact P'|cut(forall y,y<>k ->FLOOKUP(locals(set_var k val(set_locals(locals s)z)))y=FLOOKUP(locals s)y); [intros Ly;cut(hinv(set_var k val(set_locals(locals s)z))hv V/\(f=strlit "alloc" ->Ya(set_var k val(set_locals(locals s)z))k hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yy)); [intros(A1&A2);exact(conj A1(conj A2 Ly))|]|intros y Y;rewrite Yhx by(intro Q;apply Y;exact(eq_sym Q));reflexivity]].
pose proof Ent as(vs&Args&Look&Tick).
destruct Ff as[->| ->].
- destruct(YeeY s z(strlit "alloc")args pc ls rt val hp eq_refl M Ent Run Hp Hi)as((top&Top&Grow&Cap) &Keep&_).
pose proof(tracked_return s z(strlit "alloc")args pc ls rt val hp(proj1 M)eq_refl Ent Run Hp)as ->.
split;[|intros _;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|split;[exact Lo|exact Hi]]].
apply(YgNl s _ hv V top I); [exact(YI _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))) |unfold Ya;rewrite Yhx by exact Nk;exact H|exact Top|lia|exact Cap|intros x X;exact(Keep x ltac:(lia))].
- assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YcVU(set_locals ls(dec_clock s))z hp val M Hp Hi Run)as(Hz&Keep).
split;[|intros Bad;discriminate Bad].
apply(YgNl s _ hv V hp I); [exact(YI _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))) |unfold Ya;rewrite Yhx by exact Nk;exact H|exact Hz|lia|exact Hi|intros x X;exact(Keep x ltac:(lia))].
Qed.
Lemma YgNr {F} mk g(t s:state 64 F)o k n q hv V z:mk(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)=false ->caller_path mk g t(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)s ->hinv s hv V ->o=Some(None,None) ->Ya s k z ->w2n hv+40<=w2n z ->w2n z<=w2n Yy ->w2n n<=4096 ->exists s',caller_path mk g t q s' /\hinv s' hv V/\locals s'=locals s.
Proof.
intros Nm Path I ->Kz Zlo Zhi Nb;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
destruct(YvU _ _ _ _ _ _ Nm Path)as(s' &E&P').
exists s';split;[exact P'|].
pose proof E as E';destruct(YbP _ _ _ _ _ E' Logic.I)as(vs&b&ls&rt&val&u&Args&Look&Run&_& ->).
split;[|reflexivity].
cbn[extra.OPT_MMAP eval]in Args;rewrite Kz in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Y0m in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Gl:globals u=globals s)by exact(YbSd entry u _(proj1 M)Run).
apply(YgNl s _ hv V hp I);[exact(YI _ _ _ _ Run(M:mapped entry))|exact H|unfold Yn;cbn[globals set_locals];rewrite Gl;exact Hp|lia|lia|].
intros x X.
assert(N1:w2n n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(N2:w2n z+w2n n<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Zhi;lia).
assert(N3:w2n x+8<=w2n z \/w2n z+w2n n<=w2n x)by lia.
assert(Dz:Ya entry(strlit "dst")z)by reflexivity.
assert(Nz:Ya entry(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;reflexivity).
pose proof(YdAh entry z(w2n n)x Dz Nz N1 N2 N3)as Sep.
exact(Yh0(Yh guestFn_memzero)entry x(proj1 M)Sep(_,entry)(reached_root _ _)eq_refl _ _ Run).
Qed.
Definition YgNs(p:prog 64):=match p with|Seq(panLang.Call _ f(panLang.Load _(Op _[Var Local x;panLang.Const c])::_))_=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(x=strlit "pl") &&(w2n c=?32) |_=>false end.
Definition YgNt:=match YbyJ with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YgNu:=Eval vm_compute in YgNt.
Example field_stores_shape:YgNt=YgNu.
Proof. vm_compute;reflexivity. Qed.
Lemma YgNv {F} mk g(t s:state 64 F)p:caller_path mk g t p s ->mk p=true ->t=s.
Proof. intros P M;inversion P;subst;congruence. Qed.
Definition kept {F}(s:state 64 F)(hv:word 64)(ks:list varname):=List.Forall(fun k=>exists w,Ya s k w/\w2n hv+40<=w2n w/\w2n w<=w2n Yy)ks.
Lemma kept_same {F}(s s':state 64 F)hv ks:locals s'=locals s ->kept s hv ks ->kept s' hv ks.
Proof. intros L K;eapply List.Forall_impl;[|exact K];intros k(w&Hw&B);exists w;split;[unfold Ya;rewrite L;exact Hw|exact B]. Qed.
Lemma YgNw {F}(s s':state 64 F)hv ks k:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->memb k ks=false ->kept s hv ks ->kept s' hv ks.
Proof.
intros L Nm K;apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(w&Hw&B).
exists w;split;[|exact B];unfold Ya;rewrite L;[exact Hw|].
intros ->;unfold memb in Nm;assert(T:existsb(fun x=>bool_decide(k=x))ks=true)by(apply existsb_exists;exists k;split;[exact Y|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
Lemma YgNx {F}(s s':state 64 F)hv ks k w:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->Ya s' k w ->w2n hv+40<=w2n w ->w2n w<=w2n Yy ->kept s hv ks ->kept s' hv(k::ks).
Proof.
intros L Hw Lo Hi K;constructor;[exists w;auto|].
apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(v&Hv&B).
destruct(decide(y=k))as[->|Ne];[exists w;auto|exists v;split;[unfold Ya;rewrite L by exact Ne;exact Hv|exact B]].
Qed.
Ltac hdr_walk_step P I K:=lazymatch type of P with caller_path ?mk ?g ?t ?p ?st=>lazymatch p with|Seq(panLang.Store ?a ?e)?q=>let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in destruct(YgNn mk g t st a e q _ _ eq_refl P I ltac:(vm_compute;reflexivity))as(s' &P' &I' &L');pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K' |Dec ?k ?sh ?e ?q=>let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in destruct(YgNo mk g t st k sh e q _ _ eq_refl P I ltac:(discriminate))as(s' &P' &I' &L');pose proof(fun Hm=>YgNw _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K' |Seq(If ?c(panLang.Raise ?eid ?ex)panLang.Skip)?q=>let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in destruct(YgNp mk g t st c eid ex q _ _ eq_refl P I)as(s' &P' &I' &L');pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K' |DecCall ?k ?sh ?f ?args(Seq(panLang.Call ?o(strlit "memzero")[Var Local ?k2;panLang.Const ?n])?q)=>let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in let s2:=fresh "s" in let P2:=fresh "P" in let I2:=fresh "I" in let L2:=fresh "L" in let K1:=fresh "K" in let K2:=fresh "K" in destruct(YgNq mk g t st k sh f args _ _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' &z&P' &I' &A&L');destruct(A eq_refl)as(Kz&Zlo&Zhi);pose proof(YgNx _ _ _ _ k z L' Kz Zlo Zhi K)as K1;clear A P I K L';destruct(YgNr mk g t s' o k2 n q _ _ z eq_refl P' I' eq_refl Kz Zlo Zhi ltac:(vm_compute;discriminate))as(s2&P2&I2&L2);pose proof(kept_same _ _ _ _ L2 K1)as K2;clear P' I' K1 L2 Kz Zlo Zhi;hdr_walk_step P2 I2 K2|DecCall ?k ?sh(strlit "alloc")?args ?q=>let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in let K':=fresh "K" in destruct(YgNq mk g t st k sh(strlit "alloc")args q _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' &z&P' &I' &A&L');destruct(A eq_refl)as(Kz&Zlo&Zhi);pose proof(YgNx _ _ _ _ k z L' Kz Zlo Zhi K)as K';clear A P I K L' Kz Zlo Zhi;hdr_walk_step P' I' K' |DecCall ?k ?sh ?f ?args ?q=>let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in destruct(YgNq mk g t st k sh f args q _ _ eq_refl P I ltac:(discriminate)(or_intror eq_refl))as(s' &z&P' &I' &_&L');pose proof(fun Hm=>YgNw _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K' |_=>rewrite(YgNv _ _ _ _ _ P ltac:(vm_compute;reflexivity));exact(conj I K)end end.
Theorem YgNy {F}(t s:state 64 F)hv V:caller_path YgNs indexed_transactions t YgNt s ->hinv s hv V ->hinv t hv V/\kept t hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"].
Proof.
intros P I;rewrite field_stores_shape in P;unfold YgNu in P.
assert(K:kept s hv[])by constructor.
hdr_walk_step P I K.
Qed.
Definition site_mark(p:prog 64):=match p with Seq(panLang.Store a v)_=>match YAp(strlit "h")a,YAp(strlit "raw")v with Some 24,Some 32=>true|_,_=>false end|_=>false end.
Definition YgNz:=match find_binding(strlit "h")YgG with Some b=>b|None=>panLang.Skip end.
Definition YgO0:=match YgNz with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YgO1:=spine_route YgNs YbyJ.
Definition YgO2:=spine_route Yb9T YgNz.
Example header_routes:unique_route YgO1 YgNs YbyJ indexed_transactions/\ spine_check YgO1 YgNs YgNs YbyJ=true/\ unique_route YgO2 YbyN YgNz(Seq Yb9U byte_tail) /\ slot_route(strlit "h")(List.tl YgO2)YgO0=true/\ unique_route(List.tl YgO2)YbyN YgO0(Seq Yb9U byte_tail) /\ slot_route(strlit "h")YbyM byte_tail=true/\ YgNz=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YgO0/\ List.hd seq_first YgO2=binding_tail/\ YbyJ=Seq(panLang.Store(increment(strlit "h")(n2w 24))(increment(strlit "raw")(n2w 32))) (Seq(panLang.Store(increment(strlit "h")(n2w 32))(increment(strlit "raw")(n2w 52)))YgNt) /\ check_marks[]YgO0=true/\Yg8 YgO0=true/\ excludes_site Ynb YF1 YgO0=true/\ forallb(YaD site_mark Qdc.writer_family)(functions guestAst)=true/\ site_mark YbyJ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YgO3(p:prog 64):=match p with|DecCall k One f[panLang.Const w]_=>bool_decide(k=strlit "h") &&bool_decide(f=strlit "alloc") &&(w2n w=?248) |_=>false end.
Example header_alloc_closed:forallb(YaD YgO3 Ynx)(functions guestAst)=true/\ forallb(YaD YgO3 Ykd)(functions guestAst)=true/\YgO3 YgNz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgO4 {F}(start a0:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YgNz a0 ->lower<=clock a0 ->Yn a0 hp ->w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct header_alloc_closed as(C&I&Mk).
assert(A:YZ a0).
{ refine(Yld YgO3 start a0 YgNz lower C I eq_refl eq_refl _ _ _ M B U P Mk At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact Lim.
Qed.
  Theorem YgO5 {F}(start pre:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start indexed_transactions pre ->exists st hv raw,reached QG.entry_call start YbyJ st/\Ya st(strlit "raw")raw/\ Ya st(strlit "h")hv/\Ya pre(strlit "h")hv/\ memory pre(hv+n2w 24)%w=panSem.Word(raw+n2w 32)%w/\memory pre(hv+n2w 32)%w=panSem.Word(raw+n2w 52)%w/\ kept pre hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"] /\ exists hp,Yn pre hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros M B U Sv Tpre Rpre.
destruct header_routes as(U1&S1&U2&Sl2&U2r&Sl3&Hb&Hd&Hs&Marks&Pure&NoMem&Excl&Obs).
destruct raw_header_route as(_&_&Ub&_).
destruct output_floor_checks as(_&Closed&_).
destruct(YeX _ _ _ _ start pre U1(proj1 M)Rpre)as(st&Rst&Route).
pose proof(path_mapped _ _ _ _ M Rst)as Mst.
pose proof(YtS _ _ _ _ _ st pre U1 S1(proj1 Mst)Route)as Lp.
  destruct(YeX _ _ _ _ start st Ub(proj1 M)Rst)as(atb&Rb&Route2).
pose proof(YdD _ _ _ _ _ Route2)as R2.
destruct Route2 as(q1&aft& [= <-] &Eb&Rest2).
destruct(YeX _ _ _ _ start atb U2(proj1 M)Rb)as(a0&Ra0&Route3).
pose proof(YdD _ _ _ _ _ Route3)as R3.
assert(Ta0:lower<=clock a0)by(pose proof(Yas _ _ _ _(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2(cut_path_reaches _ _ _ _ _ Lp))));lia).
assert(Ar:YgO2=binding_tail::List.tl YgO2)by(vm_compute;reflexivity).
rewrite Ar in Route3,U2;destruct Route3 as(q0&b0&D0&Edge0&Rest3).
rewrite Hb in D0,Edge0,U2;cbn[descend]in D0;injection D0 as<-.
pose proof(YN _ _(proj1 M)_ _ Ra0)as C0.
destruct(Ymq _ _ _ _ _ _ _ _ a0 b0 U2 C0 Edge0)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite C0,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st0)=_=>destruct(Yd8 st0 z _ ret C0 eq_refl Call)as(p&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn a0 p)in Ptr.
assert(Ma0:mapped a0)by exact(path_mapped _ _ _ _ M Ra0).
pose proof(YgO4 start a0 lower p M B U Sv Ra0 ltac:(lia)Ptr)as Pl.
specialize(Space Pl).
set(b0:=set_var(strlit "h")(ValWord p)(set_locals(locals a0)z))in*.
  assert(Hb0:Ya b0(strlit "h")p)by(unfold b0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]).
pose proof(YnB _ _ _ _(strlit "h")b0 atb U2r Sl2(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ Ra0 Edge0))Rest3)as K1.
inversion Eb;subst;match goal with E:evaluate(Yb9U,atb)=(None,?a2)|- _=>pose proof(Yb9Z _ _ _ _ E)as K2;pose proof(YnB YbyM YbyI byte_tail YbyJ(strlit "h")a2 st(proj2 Ub)Sl3(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _(proj1 M)_ _ Rb))Rest2)as K3 end.
assert(Hst:Ya st(strlit "h")p)by(unfold Ya in*;rewrite K3,K2,K1;exact Hb0).
  pose proof(reached_child _ _ _ _ _ _ Ra0 Edge0)as Rb0.
pose proof(YN _ _(proj1 M)_ _ Rb0)as Cb0.
assert(NoInit:forall q st0 args,reached YgO0 b0 q st0 ->YJ q(strlit "mem_init")args ->False).
{ intros q st0 args R Here;pose proof(YaR _ _ Closed _ _ _ _ Cb0 NoMem R)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
change(w2n(n2w 248:word 64))with 248 in Space.
assert(Fb:YkB(YlB(w2n p+248))b0).
{ exists(Yac p(n2w 248));split;[unfold b0;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|lia]. }
assert(Rs:reached YgO0 b0 YbyJ st).
{ exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Rest3)R2). }
destruct(Yom YgO0 b0(w2n p+248)Cb0 NoInit site_mark Excl Marks Pure Fb YbyJ st Rs Obs)as(hs&Hs0&Lhs&Uhs).
  rewrite Hs in Lp.
pose proof(fun H=>YvU _ _ _ _ _ _ H Lp)as X1;specialize(X1 eq_refl);destruct X1 as(st1&E1&Lp1).
pose proof(fun H=>YvU _ _ _ _ _ _ H Lp1)as X2;specialize(X2 eq_refl);destruct X2 as(st2&E2&Lp2).
destruct(YgNk start st(proj1 M)Rst)as(en&si&pl&raw&_&_&_&_&Raw).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ Hst)(Ybj _ _ _ _ Raw)E1)as(_&W1&K1').
destruct(Ybr _ _ _ _ E1)as(L1&G1).
assert(Hst1:Ya st1(strlit "h")p)by(unfold Ya;rewrite L1;exact Hst).
assert(Raw1:Ya st1(strlit "raw")raw)by(unfold Ya;rewrite L1;exact Raw).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ Hst1)(Ybj _ _ _ _ Raw1)E2)as(_&W2&K2').
destruct(Ybr _ _ _ _ E2)as(L2&G2).
assert(Off24:w2n(p+n2w 24)%w=w2n p+24)by(apply Yq;change(w2n Yy)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Off32:w2n(p+n2w 32)%w=w2n p+32)by(apply Yq;change(w2n Yy)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:(p+n2w 24)%w<>(p+n2w 32)%w)by(intro Q;apply(f_equal(@w2n 64))in Q;lia).
assert(I2:hinv st2 p(memory st2)).
{ split;[exact(YI _ _ _ _ E2(YI _ _ _ _ E1 Mst))|split;[unfold Ya;rewrite L2;exact Hst1|split;[|intros;reflexivity]]].
exists hs;split;[unfold Yn;rewrite G2,G1;exact Hs0|split;[lia|exact Uhs]]. }
pose proof(YgNy pre st2 p(memory st2)Lp2 I2)as((_&Hpre&Floor&Words) &Kp).
exists st,p,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hpre|split;[|split;[|split;[exact Kp|exact Floor]]]]]]].
- rewrite(Words(p+n2w 24)%w ltac:(lia)ltac:(lia)),K2' by exact Ne;exact W1.
- rewrite(Words(p+n2w 32)%w ltac:(lia)ltac:(lia));exact W2.
Qed.
  Fixpoint has_index_site(p:prog 64):bool:=YgNs p||match p with|Seq a b|If _ a b=>has_index_site a||has_index_site b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_index_site b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_index_site b|_=>false end.
Definition YgO6:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_index_site(fst(snd(snd d))))(functions guestAst))).
Definition YgO7 f:=negb(memb f YgO6).
Example index_free_checks:forallb(YaD YgNs YgO7)(functions guestAst)=true/\ forallb(YaD no_mark YgO7)(functions guestAst)=true/\ excludes_site no_mark YgO7 YRR=true/\ keeps_local(strlit "h")YRR&&nobind(strlit "h")YRR=true/\ YgNs indexed_transactions=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgO8 {F}(p pre:state 64 F):code p=Yi ->reached YRR p indexed_transactions pre ->FLOOKUP(locals pre)(strlit "h")=FLOOKUP(locals p)(strlit "h").
Proof.
destruct index_free_checks as(Ex&Calls&Root&Keep&Mk).
intros C R;destruct(YOu _ _ _ _ R)as[Lr|(q&s&f&args&b&ls&rt&Rq&Here&Enter&Lb)].
- exact(YjI _ _ _ _ _ Keep Lr).
- exfalso.
assert(Cq:excludes_site no_mark YgO7 q=true).
{ clear -Rq C Root Calls;induction Rq;[exact Root|].
exact(Yy5 no_mark YgO7 Calls _ _ _ _(YN _ _ C _ _ Rq)H IHRq). }
assert(Fr:YgO7 f=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cq;try(apply andb_true_iff in Cq;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cq;apply andb_true_iff in Cq;tauto. }
pose proof(YN _ _ C _ _ Rq)as Cs.
pose proof(YeI YgNs YgO7 Ex s f args b ls rt Cs Enter Fr)as Eb.
pose proof(YaR YgNs YgO7 Ex b(set_locals ls(dec_clock s))_ _ Cs Eb(Y8 _ _ _ _ Lb))as No.
congruence.
Qed.
End QbXj.
Module QbXk.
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
Import extra.
Import QU Qaw QbXj Qan Qaa Qah QhZ QaZ8 QaXP QaXS QiS Qja QaZ5 Qis Qii Qi3 QiJ Qd4 QQ Qac Qai QaGU Qjd Qep QiU Qhu QfX Qaf QJ QaU Qaj QaS QaZ6 QaXO QaXN Qajm Qje QaZF QY QN QG QfN QcN Qae QaZD QhI QaA Qad Qcw Qe3 QbH Qce Qfd Qav.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma kept_word {F}(s:state 64 F)hv ks k:kept s hv ks ->List.In k ks ->exists w,Ya s k w/\w2n hv+40<=w2n w/\w2n w<=w2n Yy.
Proof. intros K I;exact(proj1(List.Forall_forall _ _)K k I). Qed.
Example request_tail_shape:after_request_encoding=Seq(panLang.Call(Some(None,None))(strlit "compute_requests_hash")[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]) (Seq(panLang.Call(Some(None,None))(strlit "keccak256")[panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 64)]);panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 72)]);Var Local(strlit "bh")]) (panLang.Return(Var Local(strlit "h")))).
Proof. vm_compute;reflexivity. Qed.
Lemma YgO9 {F} f args q(s t:state 64 F)r:evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(r,t) ->normal_or_return r ->exists u,locals u=locals s/\evaluate(q,u)=(r,t).
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[r1 u1]eqn:E1.
destruct r1 as[r1|].
- injection E as<- <-.
destruct(YbP _ _ _ _ _ E1 N)as(vs&p&ls&rt&v&u&_&_&_&Bad&_);discriminate Bad.
- destruct(YbP _ _ _ _ _ E1 Logic.I)as(vs&p&ls&rt&v&u&_&_&_&_& ->).
exists(set_locals(locals s)u);split;[reflexivity|exact E].
Qed.
Lemma YgOA {F}(u t:state 64 F)ret hv:Ya u(strlit "h")hv ->evaluate(after_request_encoding,u)=(Some(panSem.Return ret),t) ->ret=ValWord hv.
Proof.
intros H E;rewrite request_tail_shape in E.
destruct(YgO9 _ _ _ _ _ _ E Logic.I)as(u1&L1&E1).
destruct(YgO9 _ _ _ _ _ _ E1 Logic.I)as(u2&L2&E2).
rewrite evaluate_eqn in E2;cbn[evaluate_body eval]in E2.
assert(H2:FLOOKUP(locals u2)(strlit "h")=Some(ValWord hv))by(rewrite L2,L1;exact H).
rewrite H2 in E2;destruct(_<=? _)%N in E2;[injection E2 as<- _;reflexivity|discriminate E2].
Qed.
Example request_tail_floor_checks:check_marks[]after_request_encoding=true/\Yg8 after_request_encoding=true/\ excludes_site Ynb Yno after_request_encoding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgOB input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n -> (forall x,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si) ->w2n si+96<=w2n pl ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->ret=ValWord hdr/\exists st raw,reached QG.entry_call start YbyJ st/\Ya st(strlit "raw")raw/\ Ya st(strlit "h")hdr/\memory fin(hdr+n2w 24)%w=Word(raw+n2w 32)%w/\YaJ(w2n hdr+40)(globals fin).
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Keys Gap Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcV5 start en M B Site)as Layout.
destruct(YceS en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcV2 en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(YceT p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(YcdC en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(YceR en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&Bw).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YcfB en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ycgb pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:YoT pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Ynm in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YcgU hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaP _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
  destruct(YgO5 start pre lower M B Prior Saved ltac:(pose proof(evaluate_clock _ _ _ _ End);lia)Here)as(st&hv&raw&Rst&Raw&Hst&Hpre&W24&W32&Kp&hp&Hhp&HpLo&HpHi).
pose proof(YgO8 p pre(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site At))Next)as Hk.
unfold Ya in Hpre,Key;rewrite Hk,Key in Hpre;injection Hpre as<-.
destruct(kept_word _ _ _(strlit "txr")Kp ltac:(cbn;tauto))as(txr&Ht&TxLo&_).
unfold Ya in Ht,Dest;rewrite Dest in Ht;injection Ht as<-.
destruct(kept_word _ _ _(strlit "wr")Kp ltac:(cbn;tauto))as(wr&Hw&WrLo&_).
unfold Ya in Hw,W;rewrite W in Hw;injection Hw as<-.
set(top:=(hdr+n2w 40)%w).
assert(Top:w2n top=w2n hdr+40)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot8:(hdr+n2w 24+n2w 8)%w=(hdr+n2w 32)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Tp:YcO pre top).
{ exact(YqT pre pre hdr top T ltac:(lia)eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(Ap:YaJ(w2n top)(globals pre))by(exists hp;split;[exact Hhp|lia]).
assert(OrdA:0<n ->YyM start top arr).
{ intros Pos;destruct(Ord Pos)as(_& [Le|Kx]);[lia|right;exact Kx]. }
assert(OrdS:YyM start top(hdr+n2w 24)%w).
{ right;intros x X;pose proof(Keys x X);lia. }
assert(Pair:YMv pre(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w)by(split;[exact W24|rewrite Slot8;exact W32]).
destruct(Ycx0 input ctxt s0 k pre last top dst wd arr n mark ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w D Here End Ap Tp Dest ltac:(lia)Fit W HpM ReadA ReadN OrdA Bound ltac:(lia)Vpre Prior Saved OrdS ltac:(lia)ltac:(lia)Pair ltac:(lia))as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(Ycx2 input ctxt s0 k b last top wd ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w D Hb CreditB Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved OrdS ltac:(lia)ltac:(lia)PairB Rest ltac:(lia))as(u&last' &More&Finish&Fl&Pu).
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Path More))as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(Ycwi u last' top ret(path_mapped _ _ _ _ M Bs)Fl Finish)as(base&hp2&m&u2&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&Lk&Keep2).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Path More)HitU)as PU.
pose proof(Ycoz pre u2(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(Ycp7 true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(Ycp7 false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
destruct(kept_word _ _ _(strlit "rh")Kp ltac:(cbn;tauto))as(rh' &Hr' &RhLo&_).
unfold Ya in Hr',R;cbn[Ycp2]in R;rewrite R in Hr';injection Hr' as<-.
destruct(kept_word _ _ _(strlit "bh")Kp ltac:(cbn;tauto))as(bh' &Hb' &BhLo&_).
unfold Ya in Hb',BH;cbn[Ycp2]in BH;rewrite BH in Hb';injection Hb' as<-.
assert(Ru:Ya u2(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u2(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
assert(Hu2:Ya u2(strlit "h")hdr)by(unfold Ya;rewrite(Slots _(or_intror(or_intror(or_introl eq_refl))));rewrite Hk;exact Key).
pose proof(Ycwo u2 lastu base hp2 m rh bh top ret(path_mapped _ _ _ _ M Us) (Ycov start u2 M B Us)(Ycow start u2 M B Us)Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)Prefix ltac:(lia)U)as Out2.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YX0 Ycox YcdB Closed YgG Spine en u2 after_request_encoding(proj1 Me)(reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path0.
destruct(YsJ _ _ _ _ _ Path0 _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yx in Data;injection Data as Mem G.
split;[exact(YgOA u2 lastu ret hdr Hu2 U)|].
exists st,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|]]].
destruct Pu as(P24&_).
split;[rewrite Mem,Out2,Keep2;[exact P24|..];lia|].
destruct request_tail_floor_checks as(Mk1&Pu1&No1).
assert(Fu:YaJ(w2n hdr+40)(globals u2))by(exists hp2;split;[exact Hu|destruct Space;lia]).
pose proof(Yie _ u2 lastu _ ret(YN _ _(proj1 M)_ _ Us)Mk1 Pu1 No1 Fu U)as Fl2.
rewrite G;exact Fl2.
Qed.
End QbXk.
Module QbXl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN QaHn Qah Qaw QaHs Qag QaZ QaUv QaUw QaI9 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUx QaHq QaV0 QcB Qan Qar QaV5 QkH Qag QaB QaVR QaVL QaVS QaVT Qbd Qd4 QaHQ QaVu QaVw Qmf.
Theorem YgOC input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->Yeg p=true ->exists si pl fin key b,(exists raw,memory b pl=Word raw/\w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n si) /\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YciV b pl fin/\YZ b/\Yb5 b YcZ YcY YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824) /\ w2n si+96<=w2n fin/\ (forall digits,Yn(YcC start)digits ->w2n digits+640<=w2n si) /\ (exists lo arr count,sourceBase<=lo/\Ycl2 b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycio input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yciv c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&RawC&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
fold si in RawC;fold pl in RawC.
assert(GapRaw:w2n((base+n2w 62)+n2w 32)%w+27<=w2n si)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;exact Gap).
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(RawFront:w2n YG<=w2n((base+n2w 62)+n2w 32)%w).
{ rewrite<-WORD_ADD_ASSOC,word_add_n2w,Yq by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YcjB _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exists(base+n2w 62)%w;split;[rewrite MemB,Saved by lia;exact RawC|exact(conj RawFront GapRaw)]|];split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(YciW c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFo start d Yf4 M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Yf4,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaf _ _(proj1 mpt_scratch_checks)Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ychl input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ychl input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YclC start d Yf4 M Base(YHD _ _ D)eq_refl At)as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yn in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(Ycl8 input ctxt s0 k d c D At Dec)as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yn in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia. }
split;[|lia].
apply(Ycl4 c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.
Qed.
End QbXl.
Module QbXm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU Qaa QaM QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qah Qbs.
Local Opaque guestAst evaluate_decls.
Import Qan QaVL QaVS Qbd QaW1 QaW0 QaWJ QaWK QaWL Qa6 QaNS QaVu QaXI QaWd QbXl.
Theorem YgOD input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl raw,Ya u(strlit "si")si/\memory u si=Word pl/\memory u pl=Word raw/\w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YgOC input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b& (raw&RawB&GapR) &Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycl4 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycoa db u si arr YcZ YcY out count m lo(w2n si) (w2n fin)Yev Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Yclw finish u Code Route)as Equal;subst finish.
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,raw;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[rewrite Keep by lia;exact RawB|exact GapR].
Qed.
End QbXm.
Module QbXn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QT QN QU Qav QG2 QaW QG QHj QawD Qg1 QaXJ QbXm Qafd QaZI.
Import SourceSemantics Parameters.
Import QaX QU.
Import lemmas.
Import Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YgOE(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "payload_header") |_=>false end.
Example payload_binding_unique_check:forallb(YaD YgOE YeFN)(functions guestAst)=true/\ Ye1(fun p=>negb(separated YgOE YeFN p))QG.entry_call=[] /\ YgOE Yy7=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgOF {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start Yy7 s ->reached QG.entry_call start Yy7 t ->s=t.
Proof.
intros C A B;destruct payload_binding_unique_check as(Closed&Static&Mark).
exact(YdZd _ _ Closed QG.entry_call start Yy7 s t C Static Mark A B).
Qed.
  Theorem YgOG input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->forall si pl,Ya h(strlit "si")si ->memory h si=Word pl ->exists raw,memory h pl=Word raw/\w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Root si pl Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(Ycoe input ctxt s0 k st D Reach)as(si' &pl' &fin&key&Si' &Pl&Obj' &_&_&_&_&_&Desc).
destruct Desc as(Size&arr&n&Pa&Nu&N&_).
destruct(header_binding_scan_data st h pl' arr n(YN _ _ C _ _ Reach)Pl Pa Nu ltac:(lia)Route)as(_&Mem&_&_&_&Loc).
destruct(YgOD input ctxt s0 k st D Reach)as(si2&pl2&raw&S2&O2&R2&G2).
unfold Ya in Si,S2;rewrite Loc,S2 in Si;injection Si as ->.
rewrite Mem,O2 in Obj;injection Obj as ->.
exists raw;rewrite Mem;exact(conj R2 G2).
Qed.
End QbXn.
Module QbXo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qbw Qc0 Qav Qe0 Qmf Qiz QiC Qi7 Qag1 Qag5 Qag3 Qag4 QaZL Qag8 Qafe Qafd Qag7 QbXj QbXk QeV QbXn QbXi Qbs Qhp QaGU Qah Qaw Qan QZ QN QT QU QQ Qac QG QJ QaA Qar QPM QbY QaI QaP QbN QaQ QaS Qaa Qad QaX Qep Qdd QaB QUi QaGT QcA Qbl QeT QaO QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Definition YgOH(p:prog 64):=forall F(s caller:state 64 F),code s=Yi ->reached p s YpB caller ->FLOOKUP(locals caller)(strlit "hdr")=FLOOKUP(locals s)(strlit "hdr").
Local Lemma YgOI p q:excludes_site ProofBatch0060.Qag1.YdRV YY7 p=true ->keeps_local(strlit "hdr")p=true ->YgOH q ->YgOH(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaR _ _ ProofBatch0060.Qag1.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(YfE _ _ _ _ C E)Tail);exact(YeO _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma YgOJ key sh f args q:YY7 f=true ->key<>strlit "hdr" ->YgOH q ->YgOH(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ ProofBatch0060.Qag1.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaR _ _ ProofBatch0060.Qag1.outside_constructor _ _ _ _(YfE _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(YfE _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma YgOK key sh exp q:key<>strlit "hdr" ->YgOH q ->YgOH(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(YfE _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YgOL:YgOH constructor_tail.
Proof.
assert(Stop:YgOH YAn)by(intros F s caller C Path;rewrite(YdRi s caller C Path);reflexivity).
repeat first[exact Stop|apply YgOI;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply YgOJ;[vm_compute;reflexivity|discriminate|]|apply YgOK;[discriminate|]].
Qed.
Local Lemma environment_route:YdRW Ycpr Ypi YAn.
Proof. unfold Ycpr;repeat first[apply YdRZ|apply YdRX;[reflexivity|vm_compute;reflexivity|]]. Qed.
Local Example environment_header_slot:slot_route(strlit "hdr")Y6W YavF=true.
Proof. vm_compute;reflexivity. Qed.
  Local Definition heads:=match Ycpj with Seq a(Seq b(Seq c(Seq d(Seq e _))))=>[a;b;c;d;e] |_=>[]end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0)end.
Local Example prefix_shape:Ycpj=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1)) (Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq Yby9 YbyB)))).
Proof. vm_compute. reflexivity. Qed.
Lemma YgOM {F}(s t:state 64 F):mapped s ->evaluate(YavG,s)=(None,t) ->locals t=locals s.
Proof.
intros M E;unfold YavG in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
reflexivity.
Qed.
Lemma YgON {F}(s t:state 64 F)off e q be:off<120 ->mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(Seq(panLang.Store(be_address off)e)q,s)=(None,t) ->exists u,evaluate(q,u)=(None,t) /\mapped u/\locals u=locals s/\globals u=globals s/\ forall a,w2n a+8<=w2n be ->memory u a=memory s a.
Proof.
intros K M B Fit Run;destruct(Ya5 _ _ _ _ Run)as(u&S&R).
destruct(Ycph off e K F s u be M B Fit S)as(G&W).
exists u;split;[exact R|split;[exact(YI _ _ _ _ S M)|split;[exact(proj1(Ybr _ _ _ _ S))|exact(conj G W)]]].
Qed.
Theorem YgOO {F}(s t:state 64 F)hp fp sp hdr key:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "hdr")hdr ->w2n hdr+32<=w2n hp ->memory s(hdr+n2w 24)%w=Word key ->evaluate(before_mark(Ylo "execute_block")Ypi,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\memory t(hp+n2w 32)%w=Word key.
Proof.
intros M P O H Low K Run.
change(evaluate(Seq panLang.Skip(Seq YavG(Seq Ycpf Ycpj)),s)=(None,t))in Run.
destruct(Ya5 _ _ _ _ Run)as(i&S&R);rewrite evaluate_eqn in S;injection S as<-.
destruct(Ya5 _ _ _ _ R)as(b&Alloc&Rest).
destruct(Ya5 _ _ _ _ Rest)as(c&Clear&Writes).
destruct(Ycpe s b hp fp sp M P O Alloc)as(B&_&_&Fit&Mem).
pose proof(YgOM s b M Alloc)as Lb.
assert(Mb:=YI _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 120)));lia).
pose proof(YI _ _ _ _ Clear Mb)as Mc.
destruct(YbP _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&sh&val&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y9D b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(lia)Body)as(G&W).
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord hp));rewrite G;exact B).
assert(Kc:forall a,w2n a+8<=w2n hp ->memory(set_locals(locals b)mid)a=memory s a).
{ intros a L;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia]. }
rewrite prefix_shape in Writes.
destruct(YgON _ _ 0 _ _ hp ltac:(lia)Mc Bc Room Writes)as(d1&W1&M1&L1&G1&K1).
destruct(YgON _ _ 8 _ _ hp ltac:(lia)M1 ltac:(rewrite G1;exact Bc)Room W1)as(d2&W2&M2&L2&G2&K2).
destruct(YgON _ _ 16 _ _ hp ltac:(lia)M2 ltac:(rewrite G2,G1;exact Bc)Room W2)as(d3&W3&M3&L3&G3&K3).
destruct(YgON _ _ 24 _ _ hp ltac:(lia)M3 ltac:(rewrite G3,G2,G1;exact Bc)Room W3)as(d4&W4&M4&L4&G4&K4).
assert(Slot:w2n(hdr+n2w 24)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
apply(YbyH d4 t hp hdr key M4);[rewrite G4,G3,G2,G1;exact Bc|unfold Ya;rewrite L4,L3,L2,L1;change(FLOOKUP(locals b)(strlit "hdr")=Some(ValWord hdr));rewrite Lb;exact H|exact Room| |exact W4].
rewrite K4,K3,K2,K1,Kc by exact Slot;exact K.
Qed.
Import Qai.
Theorem YgOP input ctxt s0 k before lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start YpB before ->exists st raw be hdr,reached QG.entry_call start YbyJ st/\Ya st(strlit "raw")raw/\ Ya st(strlit "h")hdr/\Ya before(strlit "hdr")hdr/\ FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\memory before(be+n2w 32)%w=Word(raw+n2w 32)%w/\ w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n hdr/\YaJ(w2n hdr+40)(globals before).
Proof.
intros D start Prior Saved Cut A.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YdRq start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
destruct(YdQx start en(proj1 M)En)as(h2&bindings&rt&To2&Act&Eq).
destruct(YdQu input ctxt s0 k h2 D To2)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdRn input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront&Gap&SiDigit&Keys).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act Ar)as(_&Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:Ya e(strlit "si")si)end.
{ unfold Ya;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(YgOB input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(Yas _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))as(-> &st&raw&Rst&Raw&Hst&W&Fl).
destruct(YgNk start st(proj1 M)Rst)as(en3&si3&pl3&raw3&En3&Si3&P3&R3&Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YdQx start en3(proj1 M)En3)as(h3&ls3&rt3&To3&Act3&Eq3).
pose proof(YgOF start h3 h2(proj1 M)To3 To2)as ->.
destruct(Yo1 h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act3 Ar)as(_&Bd3);subst en3;subst ls3.
unfold Ya in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold Yl in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YgOG input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' &R' &FrontRaw&G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:YaJ(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(YdRe start resumed before(hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcxD start v Yn2 M Base(YHD _ _ D)eq_refl Root)as(ws&HpW&Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(YdRg input ctxt s0 k v before(hdr+n2w 40)%w(w2n(hdr+n2w 24)%w)D Root Next Arenas Floor(ex_intro _ ws(conj Wv WsLow)))as(env&E&Rest&Ae&Words).
destruct(YdRk start env before(hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab&_).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w(N.le_refl _)ltac:(lia)ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia)ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(YctX start env lower M Base Prior Saved E ltac:(pose proof(Yas _ _ _ _ Rest);lia))as(hp&fp&sp&P&O).
destruct Ae as(ptr&Pp&Lo&_);rewrite(proj1 P)in Pp;injection Pp as<-.
destruct(environment_route _ env before(proj1 Me)Rest)as(t&Path&Tail).
pose proof(YdD _ _ _ _ _ Path)as At.
pose proof(YdRi t before(YN _ _(proj1 Me)_ _ At)Tail)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Me)Path))as(last&Run&Mg).
assert(Hb:Ya before(strlit "hdr")hdr).
{ unfold Ya;rewrite(YgOL _ resumed before(YN _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(He:Ya env(strlit "hdr")hdr).
{ change(follows_route(seq_second::seq_second::Y6W)Ypi env YAn before)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Steps).
assert(Sk':evaluate(panLang.Skip,env)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,env)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
pose proof(YnB _ _ _ _ _ _ _ U' environment_header_slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Me))Steps)as Slots.
unfold Ya in*;rewrite<-(YavD _ _ _ _ _ Alloc),<-Slots;exact Hb. }
destruct(YgOO env last hp fp sp hdr _ Me P O He ltac:(lia)Kenv Run)as(Be&Cell).
exists st,raw,hp,hdr;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hb|]]]].
rewrite<-(f_equal fst Mg:memory last=memory before),<-(f_equal snd Mg:globals last=globals before).
refine(conj Be(conj Cell(conj FrontRaw(conj RawBound _))));rewrite(f_equal snd Mg:globals last=globals before);exact Ab.
Qed.
End QbXo.
Module QbXp.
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
Import QJ QN QT Qaf.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaM Qgj QvQ Qaf.
Section Prefix.
Variables(mark:prog 64->bool) (allow:funname->bool).
Fixpoint normal_prefix_effects(p:prog 64):bool:=if mark p then true else match p with|Seq a b=>effect_body YcTj(fun _ _=>false)allow a&&normal_prefix_effects b|Dec _ _ _ b=>normal_prefix_effects b|DecCall _ _ f _ b=>allow f&&normal_prefix_effects b|_=>false end.
Theorem YgOQ {F} root(start:state 64 F)addr target u p s:code start=Yi ->Ybl5 root start addr allow ->caller_path mark target u p s ->reached root start p s ->normal_prefix_effects p=true ->memory u addr=memory s addr.
Proof.
intros C Calls Path;induction Path;intros Site Check;[reflexivity|..].
all:cbn[normal_prefix_effects]in Check;rewrite H in Check.
- apply IHPath;[eapply reached_child;[exact Site|apply dec_run;eassumption]|exact Check].
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ H0))B).
exact(Ybl7 _ start addr C YcTj(fun _ _=>false)allow Calls(YcTk _ start addr)ltac:(intros;discriminate)_ A _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))H0 Logic.I).
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ H0 H1 H2 H3))B).
pose proof H0 as(vs&Args&Look&Tick);rewrite(YN _ _ C _ _ Site)in Look.
exact(Calls _ _ _ _ _ A Look _ _ _(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ H0))H1).
Qed.
End Prefix.
End QbXp.
Module QbXq.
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
Import QT Qaaz QU QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ysh(balance:bool):=Yh(if balance then guestFn_set_account_balance else guestFn_increment_nonce).
Definition YgOR(balance:bool):N:=if balance then 8 else 0.
Definition YgOS(balance:bool):exp 64:=if balance then Var Local(strlit "amount")else Op asm.Add[panLang.Load One(increment(strlit "a")(n2w 0));Const(n2w 1)].
Definition YgOT balance:=Store(increment(strlit "a")(n2w(YgOR balance)))(YgOS balance).
Definition YgOU balance:=Seq Y03(Seq(YgOT balance)Ywk).
Example sender_edit_shape balance:Ysh balance=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](YgOU balance).
Proof. destruct balance;reflexivity. Qed.
Lemma YgOV {F}(s:state 64 F)op args v:eval s(Op op args)=Some v ->N.of_nat(List.length(flatten v))=1.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _)as[ws|];[|discriminate].
destruct(list.EVERY _ _)eqn:E;[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[intros[= <-];reflexivity|discriminate].
Qed.
Definition YgOW {F}(s:state 64 F)balance:=balance=true ->forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->N.of_nat(List.length(flatten v))<=4.
End QbXq.
Module QbXr.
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
Import QT Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbXq Qdc Qav Qab QcT Qaf QG.
Import list.
Definition YgOX(p:prog 64):=match p with|DecCall _ _ f _(Seq(Call _ cp _)(Seq(Store _(Var Local k))_))=>bool_decide(f=strlit "get_account" /\cp=strlit "acct_copy" /\k=strlit "amount") |_=>false end.
Definition YgOY(f:funname):=bool_decide(f=strlit "set_account_balance").
Example balance_set_tree:forallb(Yrq YgOX YgOY)(functions guestAst)=true/\ forallb(YaD(Yiw YgOX(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YgOX(Ysh true)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgOZ {F}(start en:state 64 F)balance:code start=Yi ->reached QG.entry_call start(Ysh balance)en ->YgOW en balance.
Proof.
intros C At ->v V;destruct balance_set_tree as(Decl&Parents&Tag).
destruct(Ygm YgOX(fun _=>false)YgOY Decl Parents QG.entry_call start en(Ysh true)C eq_refl eq_refl At Tag)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vs&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "set_account_balance")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(Ysh true,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:G in Look;[|discriminate Look].
apply Bool.andb_true_iff in G as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? addr ? ? As Ts];subst;inversion Ts as[|? amount ? ? Ty Nil];subst;inversion Nil;subst.
injection Look as<- _;change(FLOOKUP(FUPDATE_LIST FEMPTY[(strlit "addr",addr);(strlit "amount",amount)])(strlit "amount")=Some v)in V.
change(Some amount=Some v)in V;injection V as<-.
assert(Shape:shape_of amount=Comb[One;One;One;One])by(exact(eq_sym Ty)).
pose proof(length_flatten_eq_size_of_shape amount ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity.
Qed.
End QbXr.
Module QbXs.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc Qdy QS2 Qda QaX.
Definition YgOa(balance:bool)(p:prog 64):=match p with|Seq(Call _ f _)(Dec k _ _ _) =>negb balance&&bool_decide(f=strlit "increment_nonce" /\k=strlit "bal") |Seq(Call _ f _)(Seq Skip(DecCall k _ g _ _))=>balance&&bool_decide(f=strlit "set_account_balance" /\k=strlit "te" /\g=strlit "te_new") |_=>false end.
Definition YgOb:=match first_before(YgOa true)YRa Qda.launch_tail with Some p=>p|None=>Skip end.
Definition YgOc(balance:bool):=if balance then YgOb else Qda.launch_tail.
Definition YgOd(balance:bool):=match YgOc balance with Seq _ q=>q|_=>Skip end.
End QbXs.
Module QbXt.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qkx Qbe Qab.
Local Opaque guestAst Yb9.
Definition YgOe(f:funname):=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
End QbXt.
Module QbXu.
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
Import QG QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QzT QhA Qkl Qgj Qdt QbJo QbXq Qaaz.
Local Abbreviation lookup:=(Yh guestFn_get_account).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QbXs Qab QaZ QbXt.
Definition YgOf {F}(en:state 64 F)balance bo off:= (forall q u field holder tab key z v,reached(Ysh balance)en lookup q ->reached lookup q setter u ->YfkB field ->YF7 u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),z) ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w) /\ (forall mid,reached(Ysh balance)en Ywk mid ->Ybl5 Ywk mid(bo+n2w off)%w YgOe).
Definition YgOg {F}(start:state 64 F)bo off balance:=forall s en,reached QG.entry_call start(YgOc balance)s ->reached(YgOc balance)s(Ysh balance)en ->YgOf en balance bo off.
End QbXu.
Module QbXv.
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
Import QG QJ Qav Qbs QQ Qan QmQ QcB Qmo QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QeI Qmf Qd4 Q7C Qnx QJ4 Qan QcB QmQ.
Example ordinary_init_exclusion:forallb(YaD YeYc before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b(s dest:state 64 F)p:code s=Yi ->YeYc(Seq a b)=false ->excludes_site YeYc before_digit_output_calls a=true ->YeYc p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qd4 QkH Qae.
Theorem YgOh {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yiu=Some(ValWord(n2w 0)) ->reached QG.entry_call s(Ydv false)u ->Yb5 u YcZ YcY YG/\ exists ws,Yn(YcC s)ws/\FLOOKUP(globals u)Yiu=Some(ValWord ws).
Proof.
intros M Base Zero Path;set(p:=Ydv false)in*.
assert(Mark:YeYc p=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(before_ordinary_workspaces YgO _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces YnI _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces Yn3 _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbLQ entry a b c M Base Mem Sha Sponge p u T3)as Layout.
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_ordinary_workspaces(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_ordinary_workspaces(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_ordinary_workspaces YbfS _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y2M,a)=(None,e))by(unfold Y2M;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YbfW _ _ None Ma(Yzy entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yiu=Some(ValWord(n2w 0))).
{ rewrite(YbfX Y2M _ _(proj1 Ma)eq_refl Before), (YbfX YgO entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(YbfU e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
split;[exact Layout|exists ws;split;[|exact(Stable p u T6)]].
change(evaluate(mpt_ssz_start,c)=(None,d))in Ssz;change(evaluate(YD5,d)=(None,e))in Mpt.
assert(Eentry:entry=set_locals FEMPTY(dec_clock s))by reflexivity;unfold YcC;rewrite<-Eentry;cbn[List.fold_left];rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
Qed.
End QbXv.
Module QbXw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Qnx QN QT Qac QY Qah Qaw QU Q63 Qak Qzn Q7J Qb32 QWQ QcA Q93 Qbl QS2 QaM QFu QkC QYu QaI Qai Qae Q8d Qaj QeI Qan Qaf ProtectedGlobal Qag.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks:first_before mark price(Ydv false)=Some YFm/\ spine_slot price(strlit "sender")sender_body=true/\ YmY validation(before_mark price Yeg1)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbXv Qgn Qmf.
Theorem YgOi input ctxt s0 k m p lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock p ->caller_path price Ygv p(Ydv false)m ->Yis start pl ->w2n YG<=w2n pl ->exists alloc key,caller_path mark YFm alloc(Ydv false)m/\ Yn alloc key/\Ya p(strlit "sender")key/\ forall a,w2n pl<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path Digit Sponge.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct admission_prefix_checks as(First&Slots&Read).
destruct(YxQ mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YSE price Ygv p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(YelW _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>Yehn start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(Yzk _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(Yehp _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start Yeg1 post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfS _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact YaeQ).
pose proof(YgH _ Env _ Read _ _ _(proj1(path_mapped _ _ _ _ M Post))Before)as Kept.
destruct(YgOh start m M Base(YHD _ _ D)At)as(_&ws&Hpws&W).
pose proof(reached_child _ _ _ _ _ _ A Edge)as Into.
assert(Stable:forall cmd u,reached sender_body(set_var(strlit "sender")v(set_locals(locals alloc)z))cmd u ->FLOOKUP(globals u)Yiu=Some(ValWord ws)).
{ intros cmd u Visit. rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ At) (eq_refl:keeps_key Yiu YNl(Ydv false)=true) (reached_trans _ _ _ _ _ _ Into Visit))). exact W. }
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros a Above Below.
destruct(Yehi start _ post lower hp key a ws M Base U P Rb Run ltac:(pose proof(Yas _ _ _ _ E);lia)Sender Hptr ltac:(lia)ltac:(lia)Below ltac:(specialize(Digit ws Hpws);lia)Stable)as(_&Word).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post),Word,Mem;reflexivity.
Qed.
Import Q2a QET Qh5 Qcx Qas QqO Qaa QZ QUt.
Theorem YgOj input ctxt s0 k first m p lower bs pl rows n bo arr cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock p ->caller_path price Ygv p(Ydv false)m ->Yis start pl ->w2n YG<=w2n pl ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->YeYl bo arr pl rows n bs cells m ->(exists c,cells c) ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) -> (forall off,List.In off[48;56] ->Yl p pl off=Yl m pl off) /\ (forall off,List.In off[56;64] ->Yl p bo off=Yl m bo off).
Proof.
intros D start U P At Cut Path Digit Sponge Mf Seed Inv Fresh(c&C)Bs Ptr Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
destruct(YgOi input ctxt s0 k m p lower pl D U P At Cut Path Digit Sponge)as(alloc&key&Head&Hp&Sender&Word).
destruct(Fresh c C)as(tx&log&buf&dir&floor&Fl&Buf&Al&Tx&Group&Scan).
destruct(ordinary_sender_allocation_cells start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Head ltac:(lia)Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap C)as(PlWords&BoWords).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Head ltac:(lia)Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap)as(G&_).
destruct G as(h&os&fs&Heap&_&_&_&Fit&_).
unfold Yn in Hp,Heap;rewrite Hp in Heap;injection Heap as<-.
destruct Inv as((_h&sk&hdr&tab&_&_&_&Order&_) &Cats).
destruct(Cats c C)as((_&_&Pl&_) &_).
split;intros off I;[rewrite<-(PlWords off I)|rewrite<-(BoWords off I)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Word;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QbXw.
Module QbXx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qbl QcA QeT QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qag Qcf.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import Q4f QKG QP1 QxR.
Definition YgOk:=Ydz[strlit "tx_has_access_list"].
Example access_flag_keeps_heap:forallb(entry_ok(strlit "heap_ptr")YgOk)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgOl {F}(start last:state 64 F)array:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YoR last ->Yn last array ->exists te,Ya last(strlit "te")te/\w2n te+200<=w2n array.
Proof.
intros M Base At H;destruct environment_to_addresses as(U&Spine&Frame).
destruct(YeX _ _ _ _ _ _ U(proj1 M)At)as(en&Site&b&u& [= <-] &Edge&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Ymq _ _ _ _ _ _ _ _ en u U(proj1 Me)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(proj1 Me)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yby8 st z ret(proj1 Me)Call)as(te&Ptr& -> &Next&Room)end.
destruct(Yby5 start en YeH M Base eq_refl Site)as(h&Hp&_&Fit&_).
change(Yn en te)in Ptr;unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;specialize(Room Fit).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 Me)).
exists te;split;[unfold Ya;rewrite(YnB Yby7(YfK "al_addrs")Yby6 YoR(strlit "te")bound last(proj2 U)Frame Cb Tail);apply YaS|].
pose proof(YtS Yby7(YfK "al_addrs") (YfK "al_addrs")Yby6 YoR bound last(proj2 U)Spine Cb Tail)as Pre.
destruct(YfS _ _ _ _ _ Pre)as(endstate&Run&Eq).
pose proof(Yao _ _ access_flag_keeps_heap(before_mark(YfK "al_addrs")Yby6,bound)Cb eq_refl _ _ Run)as G.
pose proof(f_equal snd Eq)as Gl;change(globals endstate=globals last)in Gl;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in G.
unfold Yn in H,Next;rewrite Gl,H,Next in G;injection G as ->;exact Room.
Qed.
End QbXx.
Module QbXy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Q88 Qac QaQ Q29 QJ5 QU.
Import asm.
Import QaGN QaGO QaGQ QaGP Q4w Q4f Qfd Qb2p QbXx QaGR.
Definition YgOm {F}(start:state 64 F):=forall s array,reached QG.entry_call start YoR s ->Yn s array ->exists n be key,Ya s(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=panSem.Word key/\w2n key+27<=w2n array/\ (0<n ->exists tx records,Ya s(strlit "tx")tx/\YVx s tx records array array n).
Theorem YgOn {F}(start last:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgOm start ->reached QG.entry_call start YRB last ->forall out,Yn last out ->Ybxp last out.
Proof.
intros M Base Inputs At out End;destruct(YeX _ _ _ _ _ _ Ybxn(proj1 M)At)as(s&Site&b&u&D&Edge&Tail).
assert(Path:follows_route(binding_tail::Ybxd)YwB s YRB last)by(exists b,u;auto).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeX _ _ _ _ _ _ address_array_route(proj1 M)Site)as(en&Origin&z&v&D2&Edge2&Tail2).
assert(Route:follows_route(binding_tail::Ybx6)YoR en YwB s)by(exists z,v;auto).
destruct(Ybxk start en YoR M Base eq_refl Origin)as(array&H&Floor&EnFit).
pose proof(YN _ _(proj1 M)_ _ Origin)as Cen.
destruct(YgOl start en array M Base Origin H)as(te&Te&TeLow).
destruct(Inputs en array Origin H)as(n&be&key&Nl&Small&Be&B&Earlier&Rows).
set(stop:=Yac array(n2w((n+1)*8))).
destruct(Ybxl en s array n Cen H EnFit Nl Small Route)as(A&Nn&Stop&Room);fold stop in Room,Stop.
assert(Filled:YQo s stop array(n+1)).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exact(Yeks en s array be key Cen H EnFit Nl Be B Earlier Route).
- destruct(Rows ltac:(lia))as(tx&recs&Tx&R).
exact(Ybxi en s tx recs array stop n be key Cen H EnFit Small Tx Nl Be B ltac:(lia) (N.le_refl _) (Ybxu en tx recs array array stop n ltac:(lia)R)Route). }
destruct(transaction_array_heap start s YwB M Base eq_refl Site)as(h&Hp&_&Fit&_).
unfold Yn in Hp;pose proof Stop as Cur;unfold Yn in Cur;rewrite Cur in Hp;injection Hp as<-.
destruct(Ybxo s last _ Ms Stop Fit Path)as(Keep&hi&Now&Limits).
unfold Yn in End,Now;rewrite End in Now;injection Now as<-.
exists array,(n2w n),te.
assert(Cast:w2n(n2w n+n2w 1:word 64)%w=n+1)by(rewrite word_add_n2w,w2n_n2w;apply N.mod_small;lia).
rewrite Cast.
assert(TeHere:Ya s(strlit "te")te).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "te")en s address_array_route eq_refl(YN _ _(proj1 M)_ _ Origin)Route);exact Te. }
split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "al_addrs")s last Ybxn eq_refl(proj1 Ms)Path);exact A|split].
- unfold Ya;rewrite(YnB _ _ _ _(strlit "nal")s last Ybxn eq_refl(proj1 Ms)Path);exact Nn.
- split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "te")s last Ybxn eq_refl(proj1 Ms)Path);exact TeHere|split;[exact Floor|split;[lia|split;[|exact TeLow]]]].
intros j J;destruct(Filled j J)as(L&k&K&Low);split;[lia|exists k;rewrite Keep by exact L;split;[exact K|lia]].
Qed.
End QbXy.
Module QbXz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC QaN QAG QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qa7 QaO Q9G QaC QaZ QbC QaM Qd0.
Import panProps.
Import Q4w QaN Q3s Q29 Q4f Qbg QaX QJ Qad Qae.
Local Opaque evaluate.
  Definition keyed_rows {F}(s:state 64 F)(records:word 64)(n:N)(P:word 64->Prop):=forall j,j<n ->exists k,memory s(Yg1 records(n2w j)24)=panSem.Word k/\P k.
Definition YgOo {F}(s:state 64 F)(array:word 64)(count:N)(P:word 64->Prop):=forall j,j<count ->exists k,memory s(Yg1 array(n2w j)8)=panSem.Word k/\P k.
Lemma YgOp {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(P:word 64->Prop):YVx s tx records array tab n ->keyed_rows s records n P -> (forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->keyed_rows t records n P.
Proof.
intros(_&_&Rows)K Keep j J;destruct(K j J)as(k&M&Pk);exists k;split;[|exact Pk].
rewrite Keep;[exact M|exact(proj1(Rows j J))].
Qed.
Lemma YgOq {F}(s t:state 64 F)(tab array:word 64)(j:N)(key:word 64)(P:word 64->Prop):w2n array+(j+1)*8<=w2n tab ->YgOo s array j P ->P key ->memory t(Yg1 array(n2w j)8)=panSem.Word key -> (forall cell,cell<>Yg1 array(n2w j)8 ->memory t cell=memory s cell) ->YgOo t array(j+1)P.
Proof.
intros End Old Pk W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(YbwZ array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne];[exists key;auto|].
destruct(Old i ltac:(lia))as(k&V&K);exists k;split;[|exact K].
rewrite Keep;[exact V|intro Eq;pose proof(YbwZ array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.
Theorem YgOr {F}(s t:state 64 F)(tx records array tab:word 64)(n j:N)(P:word 64->Prop):Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s Ywy(n2w j) ->YVx s tx records array tab n ->keyed_rows s records n P ->YgOo s array(j+1)P ->j<n ->w2n array+(n+1)*8<=w2n tab ->evaluate(YKY,s)=(None,t) ->keyed_rows t records n P/\YgOo t array(j+2)P.
Proof.
intros T A I Rows KR KS J Room Run;rewrite address_row_code in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
destruct Rows as(C&Low&All);pose proof(Ybwq s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya5 _ _ _ _ Tail)as(z&Bump&Next).
destruct(Yc5 _ _ _ _ Bump)as(w&_& ->);destruct(Yc5 _ _ _ _ Next)as(w2&_& ->).
destruct(KR j J)as(key&Cell&Pk).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en Ywy(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(Yg1 records(n2w j)24))by apply YaS.
assert(Dst:eval en YbwW=Some(ValWord(Yg1 array(n2w(j+1))8))).
{ cbn[YbwW eval extra.OPT_MMAP];rewrite Ae,(Ybj en _ _ _ Ie),word_add_n2w.
unfold Yg1;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybj en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(W&Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite YbwZ in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(YgOp s u tx records array tab n P(conj C(conj Low All))KR Below)|].
replace(j+2)with((j+1)+1)by lia;exact(YgOq s u tab array(j+1)key P ltac:(lia)KS Pk W Frame).
Qed.
Theorem YgOs {F}(tx records array tab:word 64)(n:N)(P:word 64->Prop):forall j(s t:state 64 F),Ya s(strlit "al_addrs")array ->Ya s Ywy(n2w j) ->Ya s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab -> (n=0 \/Ya s(strlit "tx")tx/\YVx s tx records array tab n/\keyed_rows s records n P) ->YQo s tab array(j+1) ->YgOo s array(j+1)P ->evaluate(YXl,s)=(None,t) ->YQo t tab array(n+1) /\YgOo t array(n+1)P.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t A I Nl J Room Rows Old OldK Run.
assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
change(evaluate(While Ybws YKY,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybwt s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;replace n with j by lia;exact(conj Old OldK). }
destruct Rows as[Z|(T&Rows&KR)];[lia|].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YKY,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfU YKY eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(Ybwr(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru&Bu&Iu).
destruct(YgOr(dec_clock s)u tx records array tab n j P T A I Rows KR OldK Lt Room Row)as(KRu&KSu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YKY eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaN.Ybg(strlit "al_addrs")YKY eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaN.Ybg(strlit "nal")YKY eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
replace(j+2)with(j+1+1)in Bu,KSu by lia.
exact(IH(clock u)ltac:(lia) (j+1)u eq_refl t Au Iu Nu ltac:(lia)Room(or_intror(conj Tu(conj Ru KRu)))Bu KSu Run).
Qed.
  Theorem YgOt {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->w2n array+(n+1)*8<=w2n tab -> (n=0 \/Ya s(strlit "tx")tx/\YVx s tx records array tab n/\keyed_rows s records n P) ->follows_route Ybx6 Y06 s YwB t ->YQo t tab array(n+1) /\YgOo t array(n+1)P.
Proof.
intros A Nl Be Cell Low Pk Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst.
match goal with E:evaluate(YbwY,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(Ybwb s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(W0&Keep).
assert(Z0:Yg1 array(n2w 0)8=array)by(unfold Yg1;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
assert(FirstK:YgOo u array 1 P).
{ apply(YgOq s u tab array 0 key P ltac:(lia));[intros j J;lia|exact Pk|rewrite Z0;exact W0|rewrite Z0;exact Keep]. }
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a)by(intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Ru:n=0 \/Ya u(strlit "tx")tx/\YVx u tx records array tab n/\keyed_rows u records n P).
{ destruct Rows as[Zr|(T&Rs&KR)];[left;exact Zr|right].
destruct(Ybr _ _ _ _ Put)as(Lu&_).
split;[unfold Ya;rewrite Lu;exact T|split;[exact(Ybwp s u tx records array tab n Rs Below)|exact(YgOp s u tx records array tab n P Rs KR Below)]]. }
destruct(Ybr _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YXl,?st)=(None,?last) |- _=>apply(YgOs tx records array tab n P 0 st last); [apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaS|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|apply N.le_0_l|exact Room| |exact First|exact FirstK|exact E]end.
destruct Ru as[Zr|(T&Rs&KR)];[left;exact Zr|right;split;[|split;[exact Rs|exact KR]]].
apply Yat;[discriminate|apply Yat;[discriminate|exact T]].
Qed.
Theorem YgOu {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):code s=Yi ->Yn s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->w2n(Yac array(n2w((n+1)*8)))<=w2n tab -> (n=0 \/Ya s(strlit "tx")tx/\YVx s tx records array tab n/\keyed_rows s records n P) ->follows_route(binding_tail::Ybx6)YoR s YwB t ->YQo t tab array(n+1) /\YgOo t array(n+1)P.
Proof.
intros C H Fit Small Nl Be Cell Low Pk End Rows(q&u& [= <-] &Edge&Path).
destruct(Ybxh s u array n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
apply(YgOt u t tx records array tab n be key P);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- destruct Rows as[Zr|(T&Rs&KR)];[left;exact Zr|right].
split;[unfold Ya;rewrite L,FLOOKUP_UPDATE;exact T|split;[unfold YVx in*;rewrite Mem;exact Rs|unfold keyed_rows in*;rewrite Mem;exact KR]].
Qed.
Import Parameters.
  Lemma YgOv {F}(s:state 64 F)tx records array tab tab' n:YVx s tx records array tab n ->w2n tab<=w2n tab' ->YVx s tx records array tab' n.
Proof.
intros(C&Low&Rows)Le;split;[exact C|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B&k&K&L);split;[exact B|exists k;split;[exact K|lia]].
Qed.
  End QbXz.
Module QbY0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qbl Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ QU.
Import asm.
Import QaC QaGN QaGJ QaGS.
Lemma YgOw x y:(forall k,QaN.framed k x=true) ->Yby1 x ->Yby1 y ->Yby1(Seq x y).
Proof.
intros Frame X Y F s t te M Te Values Fit Run;destruct(Ya5 _ _ _ _ Run)as(u&Head&Tail).
destruct(X F s u te M Te Values Fit Head)as(G&W).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaN.Ybg k _(Frame k)_ _ _ Head Logic.I)).
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite L;exact Te).
assert(Vu:Ybxw u)by(intros k K v;rewrite L;apply Values,K).
destruct(Y F u t te(YI _ _ _ _ Head M)Tu Vu Fit Tail)as(Gt&Wt);split;[congruence|intros a H;exact(eq_trans(Wt a H)(W a H))].
Qed.
Lemma YgOx g x y:Yby1 x ->Yby1 y ->Yby1(If g x y).
Proof. intros X Y F s t te M Te Values Fit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _)in Run;[exact(X _ _ _ _ M Te Values Fit Run)|exact(Y _ _ _ _ M Te Values Fit Run)]. Qed.
Lemma YgOy k sh f args body:k<>strlit "te" ->Ybxv k=false ->Yby3 f=true ->Yby1 body ->Yby1(DecCall k sh f args body).
Proof.
intros Diff No Flag Inner F s t te M Te Values Fit Run;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Call&Body& ->).
rewrite(proj1 M)in Look;pose proof(Yby4 f Flag _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)Call)as Data.
pose proof(f_equal fst Data)as Mem;change(memory z=memory s)in Mem;pose proof(f_equal snd Data)as Glob;change(globals z=globals s)in Glob.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Ten:Ya en(strlit "te")te)by(apply Yat;[exact Diff|exact Te]).
assert(Ven:Ybxw en).
{ intros name H v;unfold en;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=name));[congruence|apply Values,H]. }
destruct(Inner F en u te(YI _ _ _ _ Call M)Ten Ven Fit Body)as(G&W).
split;[change(globals u=globals s);exact(eq_trans G Glob)|intros a H;change(memory u a=memory s a);rewrite W by exact H;exact(f_equal(fun m=>m a)Mem)].
Qed.
Definition YgOz:=before_mark YbxJ YRB.
Theorem YgP0:Yby1 YgOz.
Proof.
unfold YgOz.
repeat first[apply YgOw;[intro;reflexivity| |]|apply YgOy;[discriminate|reflexivity|reflexivity|]|apply YgOx|apply Yby2;[lia|first[apply Ybxy;reflexivity|apply Ybxz|apply Yby0|intros F s v _[= <-];eexists;reflexivity]]|solve[intros F s t te M T V R E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]].
Qed.
End QbY0.
Module QbY1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qdy Qg2 QtU QeT QbN Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaGI.
Import asm.
Import QaGN QxR QaGJ.
Definition YgP1:=spine_route YbxJ YRB.
Example fields_to_hash:unique_route YgP1 YbxJ YRB Ybx8/\ spine_check YgP1 YbxJ YbxJ YRB=true/\ slot_route(strlit "al_addrs")YgP1 YRB=true/\ slot_route(strlit "nal")YgP1 YRB=true/\ slot_route(strlit "te")YgP1 YRB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbY1.
Module QbY2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QcA QeT QbN Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Q9G Qac QaQ Q29 QaGI QJ5 QU.
Import asm.
Import QaGN QaGQ QaGP QbY0 QaGS QbY1 QaGJ.
Lemma YgP2 {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YRB u ->exists out,Yn u out/\w2n out<=w2n Yy.
Proof.
intros M Base At;destruct(YeX _ _ _ _ _ _ Ybxn(proj1 M)At)as(en&Site&b&v&D&Edge&Tail).
destruct(transaction_array_heap s en YwB M Base eq_refl Site)as(h&Hp&_&Fit&_).
destruct(Ybxo en u h(path_mapped _ _ _ _ M Site)Hp Fit ltac:(exists b,v;auto))as(_&stop&Ptr&Limits).
exists stop;split;[exact Ptr|lia].
Qed.
Theorem YgP3 {F}(s:state 64 F):mapped s ->base_addr s=n2w sourceBase -> (forall u h,reached QG.entry_call s YRB u ->Yn u h ->Ybxp u h/\Ybxw u) ->Ybxq s.
Proof.
intros M Base Inputs last out At Hp;destruct fields_to_hash as(U&Spine&AFrame&NFrame&TFrame).
destruct(YeX _ _ _ _ _ _ U(proj1 M)At)as(en&Site&b&v&D&Edge&Tail).
assert(Path:follows_route YgP1 YRB en Ybx8 last)by(exists b,v;auto).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YgP2 s en M Base Site)as(h&H&Fit).
destruct(Inputs en h Site H)as((array&n&te&A&Nl&T&Floor&End&Old&TeLow) &Scalars).
pose proof(YtS YgP1 YbxJ YbxJ YRB Ybx8 en last U Spine(proj1 Me)Path)as Pre.
destruct(YfS _ _ _ _ _ Pre)as(z&Run&Eq).
destruct(YgP0 F en z te Me T Scalars ltac:(pose proof(w2n_lt array);lia)Run)as(G&W).
pose proof(f_equal snd Eq)as Gz;change(globals z=globals last)in Gz;unfold Yn in Hp,H;rewrite<-Gz,G,H in Hp;injection Hp as<-.
exists array,n,te;split;[unfold Ya;rewrite(YnB _ _ _ _ _ en last U AFrame(proj1 Me)Path);exact A|split].
- unfold Ya;rewrite(YnB _ _ _ _ _ en last U NFrame(proj1 Me)Path);exact Nl.
- split;[unfold Ya;rewrite(YnB _ _ _ _ _ en last U TFrame(proj1 Me)Path);exact T|split;[exact Floor|split;[exact End|split;[|exact TeLow]]]].
pose proof(f_equal fst Eq)as Mem;change(memory z=memory last)in Mem.
intros j J;destruct(Old j J)as(L&k&K&Low);split;[exact L|exists k;split;[|exact Low]].
rewrite<-Mem,W;[exact K|rewrite YbwZ by(pose proof(w2n_lt h);lia);lia].
Qed.
End QbY2.
Module QbY3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QaGN QeL QaGP.
Lemma YgP4 {F}(s:state 64 F)p:eval s(Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)])=Some(ValWord p) ->exists n,Ya s(strlit "nkeys")n.
Proof. cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(locals s)(strlit "nkeys"))as[[[n]| | ]|]eqn:Nk;try discriminate;intros _;exists n;exact Nk. Qed.
Theorem YgP5 {F}(start t:state 64 F):code start=Yi ->reached QG.entry_call start YRB t ->exists keys n,Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n.
Proof.
intros Cs At;destruct(YeX _ _ _ _ _ _ Ybxn Cs At)as(s&Site&b&u& [= <-] &Edge&Tail).
pose proof(YN _ _ Cs _ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ s u Ybxn C Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A;let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-;destruct(YB5 _ _ _ _ V)as(p&r&Prod&_& ->).
destruct(YgP4 s p Prod)as(n&Nk).
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st z _ ret C eq_refl Call)as(keys&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(b:=st)in Tail end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
exists keys,n;split.
- unfold Ya;rewrite(YnB Ybxd Ybxm Ybxc YRB(strlit "al_keys")b t(proj2 Ybxn)eq_refl Cb Tail);apply YaS.
- unfold Ya;rewrite(YnB Ybxd Ybxm Ybxc YRB(strlit "nkeys")b t(proj2 Ybxn)eq_refl Cb Tail);apply Yat;[discriminate|exact Nk].
Qed.
End QbY3.
Module QbY4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qdy Qg2 QtU QbN Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QaGN QaGP QxR Qmm.
Definition YgP6:=spine_route Ybxm Y94.
Lemma YgP7:unique_route(seq_second::YgP6)Ybxm(Seq YbEP Y94)YRB/\slot_route(strlit "index")YgP6 Y94=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbY4.
Module QbY5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB Qda QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy QiP.
Import alignment.
Import Qcf.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QaGN QeL QaGP QaGS QbY3 QbY4 Qmm.
Lemma YgP8 {F}(s t:state 64 F):evaluate(YbEP,s)=(None,t) ->exists i,Ya t(strlit "index")i.
Proof.
intros E;unfold YbEP in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Op Add[loc "index";panLang.Const(n2w 1)]))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
destruct(YB5 _ _ _ _ V)as(i&_&I&_);exists i;exact I.
Qed.
Lemma YgP9 {F}(start t:state 64 F):code start=Yi ->reached QG.entry_call start YRB t ->exists i,Ya t(strlit "index")i.
Proof.
intros C At;destruct YgP7 as(U&Frame);destruct(YeX _ _ _ _ _ _ U C At)as(s&Site&b&u& [= <-] &Edge&Tail).
inversion Edge;subst;lazymatch goal with E:evaluate(YbEP,s)=(None,?st)|-_=>destruct(YgP8 s st E)as(i&I);exists i;unfold Ya;rewrite(YnB YgP6 Ybxm Y94 YRB(strlit "index")st t(proj2 U)Frame(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ C _ _ Site))Tail);exact I end.
Qed.
Theorem YgPA {F}(start t:state 64 F):mapped start ->(exists array,Ya t(strlit "al_addrs")array) ->reached QG.entry_call start YRB t ->Ybxw t.
Proof.
intros M(array&A)Site.
destruct(YgP5 start t(proj1 M)Site)as(keys&n&Ks&N).
destruct(YgP9 start t(proj1 M)Site)as(i&I).
intros name K v V;apply Ync in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];unfold Ya in*;first[rewrite A in V|rewrite Ks in V|rewrite N in V|rewrite I in V];injection V as<-;eexists;reflexivity.
Qed.
End QbY5.
Module QbY6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QZ Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaGD QaQ QaGL QU.
Import asm.
Import QaGQ Q4f QbY2 QbY5 QbXy Qb2v QaXe.
Definition YgPB {F}(start:state 64 F):=forall s tx n,reached QG.entry_call start YoR s ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->0<n ->(n+1)*8<dimword 64 ->Ycq8 s tx/\Yl s tx 216=panSem.Word(n2w n).
Theorem YgPC {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgOm start ->YgPB start ->Ybwj start/\Yel0 start.
Proof.
intros M Base Data Widths;split.
- apply(YbxO start M), (Ybxt start M Base), (YgP3 start M Base).
intros u h Site H;pose proof(YgOn start u M Base Data Site h H)as A;split;[exact A|].
apply(YgPA start u M);[destruct A as(array&n&te&Ar&_);exists array;exact Ar|exact Site].
- intros u array At Hp;destruct(Data u array At Hp)as(n&be&key&Nl&Small&Be&Val&Low&Rows).
destruct(N.eq_dec n 0)as[->|Pos];[left;exact Nl|right].
destruct(Rows ltac:(lia))as(tx&recs&Tx&R).
exists n,tx,recs,be,key;split;[exact Nl|split;[exact Small|split;[exact Tx|split;[exact Be|split;[exact Val|split;[exact Low|split;[exact R|exact(Widths u tx n At Tx Nl ltac:(lia)Small)]]]]]]].
Qed.
End QbY6.
Module QbY7.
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
Import QG QJ Qaf QN QT QU QaM QbXp Q4f Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbg QZ QTP QaX QbN Qdd Qep QbC QSg.
Definition YgPD:=If(Cmp asm.NotEqual(Var Local(strlit "hal"))(panLang.Const(n2w 0))) (Assign Local(strlit "nal")(YjY(strlit "tx")216))Skip.
Definition YgPE:=DecCall(strlit "hal")One(strlit "tx_has_access_list")[Var Local(strlit "tx")](Seq YgPD YoR).
Definition YgPF:=Dec(strlit "nal")One(panLang.Const(n2w 0))YgPE.
Example access_count_route:unique_route[declaration_tail;binding_tail;seq_second](YfK "al_addrs")YgPF YoR.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgPG {F} key body(s t:state 64 F):child_run(Dec key One(panLang.Const(n2w 0))body)s body t ->t=set_var key(ValWord(n2w 0))s.
Proof. intro E;inversion E;subst;match goal with H:eval _(panLang.Const _) =_|- _=>injection H as<- end;reflexivity. Qed.
Theorem YgPH {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YoR s ->Ya s(strlit "nal")(n2w 0) \/exists tx n,Ya s(strlit "tx")tx/\Ya s(strlit "nal")n/\Yl s tx 216=panSem.Word n.
Proof.
intros C At;destruct(YeX _ _ _ _ _ _ access_count_route C At)as(en&Seen&b&a& [= <-] &D&f&u& [= <-] &Call&q&last& [= <-] &Edge&_& <-).
pose proof(YN _ _ C _ _ Seen)as Ce.
pose proof(YgPG _ _ _ _ D)as ->.
destruct(Ymq _ _ _ _ _ _ _ _ _ _(proj2 access_count_route) (Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi)Call)as(pc&ls&rt&val&z&_&_& ->).
assert(Ne:YgPD<>YoR)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(YcHG YgPD YoR _ _ Ne Edge)as Run.
unfold YgPD in Run;destruct(YrC _ _ _ _ Run)as[(w&_&_&SetRun)| ->].
- destruct(Yc5 _ _ _ _ SetRun)as(v&Read& ->);destruct(YgT _ _ _ Read)as(n& ->).
destruct(YMg _ _ _ _ Read)as(tx&Tx&Cell).
right;exists tx,n;split;[unfold Ya in Tx|-*;cbn[set_var set_locals locals]in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply YaS|exact Cell]].
- left;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbY7.
Module QbY8.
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
Import QJ QN QT QaM QbXp Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZ QaX QaXe.
Import Qae QWx QhC.
Lemma YgPI p j:16<=w2n(Ymu p j) ->w2n(Yg1 p j 24)+16=w2n(Ymu p j).
Proof.
intro H;assert(E:Yg1 p j 24=(Ymu p j-n2w 16)%w)by(unfold Yg1,Ymu;stack_removeProof.wring).
rewrite E,word_sub_w2n by(apply WORD_LS;exact H);change(w2n(n2w 16:word 64))with 16;lia.
Qed.
Theorem YgPJ {F}(s:state 64 F)tx n array:Ycq8 s tx ->Yn s array ->Yl s tx 216=panSem.Word n ->0<w2n n ->exists p,Yl s tx 208=panSem.Word p/\w2n(tx+n2w 208)%w+8<=w2n array/\ w2n n<=123032918/\forall j,w2n j<w2n n ->w2n(Yg1 p j 24)+8<=w2n array.
Proof.
intros(p&count&ws&Addr&Number&_&_&_& (hp&fp&sp& (H&_) & (_&Top&_) &TxFit&End) &Low)Hp Num Pos.
rewrite Num in Number;injection Number as<-.
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
change scratchStart with 2952790016 in Top.
assert(Small:w2n n<=123032918).
{ destruct(N.le_gt_cases(w2n n)123032918)as[Yes|Big];[exact Yes|].
pose proof(End(n2w 0)Pos)as First.
pose proof(End(n2w 123032918)Big)as TooFar.
assert(Step:Ymu p(n2w 123032918)=(Ymu p(n2w 0)+n2w 2952790032)%w)by(unfold Ymu;stack_removeProof.wring).
rewrite Step,Yq in TooFar by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists p;split;[exact Addr|split;[rewrite Yq by(pose proof(w2n_lt array);lia);lia|split;[exact Small|]]].
intros j J;pose proof(Low j J)as L;pose proof(End j J)as U;pose proof(YgPI p j ltac:(lia));lia.
Qed.
End QbY8.
Module QbY9.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import Qaj QhC QZ.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX.
Import Qr7 Qbe QhC ProtectedGlobal.
Import QaXe QbY8 QbXz.
  Definition YgPK {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=Ycq8 s tx/\forall p n,Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.
Lemma YgPL {F}(s:state 64 F)tx p n j:Ycq8 s tx ->Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word n ->j<w2n n ->exists hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\ w2n tx+384<=w2n(Yg1 p(n2w j)24) /\w2n(Yg1 p(n2w j)24)+8<=w2n hp.
Proof.
intros(p' &n' &ws&B&Count&_&_&_& (hp&fp&sp&Ptr&Ok&_&Region) &Above)P N J.
rewrite P in B;injection B as<-;rewrite N in Count;injection Count as<-.
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Above _ Jw)as A;pose proof(Region _ Jw)as R.
pose proof(YgPI p(n2w j)ltac:(clear -A;lia))as RS.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ok|split;lia]].
Qed.
Lemma YgPM {F}(s t:state 64 F)tx P:Yx t=Yx s ->YgPK s tx P ->YgPK t tx P.
Proof.
intros MG(L&K);split;[exact(Ycq9 s t tx MG L)|].
unfold keyed_rows,Yl in*;rewrite(f_equal fst MG:memory t=memory s);exact K.
Qed.
End QbY9.
Module QbYA.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QhA QbXp.
Definition YgPN(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
Definition YgPO f:=bool_decide(f=strlit "calculate_blob_gas_price").
End QbYA.
Module QbYB.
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
Import QG QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9.
Import ProtectedGlobal.
Import Qbd Qa3C QgG Qdc QKG.
Definition YgPP(p:prog 64):=match p with|DecCall k _ f[] (Seq(Store _(Var Local n))_)=>bool_decide(k=strlit "te" /\f=strlit "te_new" /\n=strlit "sender") |_=>false end.
Example environment_after_block:forallb(cut_entry YiI YgPP YwV)(functions guestAst)=true/\ YfA YiI YgPP YwV QG.entry_call=true/\ YfA YiI YgPP YwV YeH=false/\ forallb(YaD YgPP Qdc.writer_family)(functions guestAst)=true/\ excludes_site YgPP Qdc.writer_family Yup=true/\ forallb(YaD YgPP YRp)(functions guestAst)=true/\excludes_site YgPP YRp Yq9=true/\ YgPP Yaq=false/\YgPP(Seq Yq9 Ytm)=false/\YgPP YeH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbYB.
Module QbYC.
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
Import QJ QN QT Qdy QS2 QaM QbXp QvQ Qb3R QKG Q4f Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgPQ:=match record_store_prefix 6(strlit "te")200 YRa Yby6 with Some q=>q|None=>Skip end.
Example environment_count_cut:record_store_prefix 6(strlit "te")200 YRa Yby6=Some YgPQ/\ first_before(YfK "al_addrs")YRa YgPQ=Some YoR/\ normal_prefix_effects(YfK "al_addrs")(returning_tree(fun _=>false)8)YgPQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbYC.
Module QbYD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ QaM QaX QbXz QN QT QZ.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition YgPR {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=forall p n,Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.
    End QbYD.
Module QbYE.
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
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QhA QbJp QbJr.
Import Qab QbXu.
Import Qda QaX QbXs QS2 QaM QbXp Qb3R QKG Q4f Qak QJ QN QT.
Import alignment.
Import QS2 QaM.
Import Base.
Import QJ QT QN Qef QaX Qab.
Import finite_map alist.
Import QN QT QaH Qak QiB Qda QaX Qa2 Qa7 Qbe QbX Qa9z QaT QaM QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import QJ Qak QaM QaX QN QT QbYA QbXs QbXu QbYC QbJr Qb3R QbXp QKG Q4f QS2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YFu:=YfK "al_addrs".
Example array_cut_shapes:first_before YgPN YFu YfkF=Some Qda.launch_tail/\ first_before(YgOa true)YFu(YgOd false)=Some(YgOc true) /\ record_store_prefix 6(strlit "te")200 YFu Yby6=Some YgPQ/\ first_before YFu YFu YgPQ=Some YoR/\ YFu Ygv=false/\YFu YfkD=false/\YFu YoR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example after_edit_shape:YgOd true=Seq Skip YeH/\ YeH=DecCall(strlit "te")One(strlit "te_new")[]Yby6.
Proof. split;reflexivity. Qed.
Local Abbreviation lookup:=(Yh guestFn_get_account).
Example price_array_shapes:Yun=Seq Skip YfkC/\ YfkC=DecCall(strlit "tx_blob_gas_used")One(strlit "calculate_total_blob_gas")[Var Local(strlit "tx")]YfkD/\ YfkD=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]YfkF/\ YFu YfkC=false/\YFu YeH=false/\ Qda.launch_tail=YgOc false.
Proof. vm_compute;repeat split;reflexivity. Qed.
  End QbYE.
Module QbYF.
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
Import Qad.
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QhA Qae.
Import Qab.
Import QaX QJa Qac QQ Qb3T QS2 QaM QbXp Qgj QvQ QY Qaa Qb3R QKG Q4f Qak QJ QG QN QT Qaf Qbl QU.
Import alignment.
Import QS2 QQ Qaa QaM QY.
Import Base.
Import QJ QT QN Qaf Qgj Qef QU QaX QG Qab.
Import finite_map alist.
Import QN QT QaH QG Qak QiB QaX QZ Qa2 Qa7 Qbe QQ QbX Qae Qa9z Qad QaT Qaa QaM Qbl QJ Qgj QvQ QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QY QU Qak QWQ QaM QaX QhC QQ QN QT QZ Qac Qae Qaa QbYC Qb3T Qb3R QJa QcA QbXp QbYD QKG Q4f QS2 QbYE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YgPS {F}(s:state 64 F)(tx top:word 64):=w2n tx+400<=w2n top/\ forall q n,Yl s tx 208=panSem.Word q ->Yl s tx 216=panSem.Word n ->forall j,j<w2n n ->w2n(Yg1 q(n2w j)24)+8<=w2n top.
Example environment_tx_slot:spine_slot YFu(strlit "tx")YeH=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YgPT {F}(start e u:state 64 F)a hp:mapped start ->reached QG.entry_call start YeH e ->caller_path YFu YoR u YeH e ->Yn e hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->memory u a=memory e a.
Proof.
intros M R9 P9 H9 Lo9 Hi9.
destruct array_cut_shapes as(_&_&Rs&Fn3&_&_&N3).
destruct price_array_shapes as(_&_&_&_&N5&_).
destruct after_edit_shape as(_&E10).
pose proof(YN _ _(proj1 M)_ _ R9)as Cp.
rewrite E10 in P9,R9;rewrite E10 in N5.
destruct(YSE _ _ _ _ _ _ _ _ _ N5 P9)as(pc9&ls9&rt9&v9&z9&Ent9&Run9&Edge9&P10).
pose proof Ent9 as(vs9&_&L9&_).
assert(Fn9:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yal e _ _ _ _ _ _ _ _ Cp Fn9 L9)as ->.
destruct(new_environment_heap_prefix(set_locals ls9(dec_clock e))z9 v9 Cp Run9)as(ptr&Pp& -> &Older).
change(Yn e ptr)in Pp;unfold Yn in Pp,H9;rewrite H9 in Pp;injection Pp as<-.
assert(K9:memory z9 a=memory e a)by(apply Older;[change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia|lia]).
pose proof(reached_child _ _ _ _ _ _ R9 Edge9)as R10.
lazymatch type of P10 with caller_path _ _ _ _ ?st=>set(b10:=st)in*end.
assert(Te:Ya b10(strlit "te")hp)by(unfold b10,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfS _ _ _ _ _ P10)as(t11&Ev11&MG).
assert(Lt:w2n a<w2n hp)by lia.
assert(Fit:w2n hp+200<dimword 64)by(change(w2n hp+200<18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia).
destruct(YemK _ _ _ _ _ _ Rs b10 t11 hp a(path_mapped _ _ _ _ M R10)Te Lt Fit Ev11)as(mid&Visit&Tail&_&_&Words).
destruct environment_count_cut as(_&_&Check12).
destruct(YemL _ _ _ _ Fn3 mid t11 Tail)as(u12&last&Path12&Rem&Mem&_).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R10 Visit))as C11.
assert(No12:Ybl5 YgPQ mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgOQ _ _ _ mid a _ _ _ _ C11(YcTl _ _ mid a C11 No12 8)Path12(reached_root _ _)Check12)as K12.
assert(Last:last=u12).
{ assert(Bm:before_mark YFu YoR=Skip)by(destruct YoR;cbn[before_mark];rewrite N3;reflexivity).
rewrite Bm,evaluate_eqn in Rem;cbn[evaluate_body]in Rem;injection Rem as<-;reflexivity. }
subst last.
transitivity(memory t11 a);[exact(f_equal(fun mm=>mm a)(eq_sym(f_equal fst MG)))|].
rewrite Mem,K12,Words;exact K9.
Qed.
Theorem YgPU {F}(start e u:state 64 F)tx top P:mapped start ->reached QG.entry_call start YeH e ->caller_path YFu YoR u YeH e ->Ya e(strlit "tx")tx ->YgPR e tx P ->YgPS e tx top -> (exists hp,Yn e hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy) ->Ya u(strlit "tx")tx/\YgPR u tx P.
Proof.
intros M R Pa Tx K(Top&Band)(hp&H&Th&Hl).
assert(Kept:forall a,w2n a+8<=w2n top ->memory u a=memory e a).
{ intros a A;exact(YgPT start e u a hp M R Pa H ltac:(lia)Hl). }
split;[unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ Pa environment_tx_slot);exact Tx|].
assert(Hd:forall d,d<=216 ->Yl u tx d=Yl e tx d).
{ intros d Dd;unfold Yl;apply Kept;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
intros q n Bq Bn;rewrite Hd in Bq,Bn by lia.
intros j J;destruct(K q n Bq Bn j J)as(kk&Mk&Pk);exists kk;split;[|exact Pk].
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Band q n Bq Bn(w2n(n2w j:word 64))Jw)as Bj;rewrite n2w_w2n in Bj.
rewrite(Kept _ Bj);exact Mk.
Qed.
End QbYF.
Module QbYG.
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
Import QG QJ QQ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY.
Import Qv0 Qai ProtectedGlobal.
Import Qbz Qa3C Qak Qdc QbJl Qef QiB Qbe QaQ QgV QhA QeA QaE QiN Qab.
Theorem Y0v {F}(start c:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ygv c ->lower<=clock c ->FLOOKUP(globals c)(strlit "bo")=Some(ValWord bo) ->exists key log,w2n key+64<=w2n log/\w2n log+YP<=w2n bo/\ forall p u,reached Ygv c p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M B Prior Saved Root Time Name.
destruct(YS9 _ _ start c lower admission_after_record M B Prior Saved Root Time)as(b&init&Bo&At&Heap&Path).
rewrite Name in Bo;injection Bo as<-.
destruct(Ycxq start init bo M B At Heap)as(key&log&L&H&Stable).
exists key,log;split;[exact L|split;[exact H|]];intros p u U;exact(Stable _ _(reached_trans _ _ _ _ _ _ Path U)).
Qed.
End QbYG.
Module QbYH.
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
Import QN QT QQ QaQ Qaa QiF Qef QJ Qnj Qai QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ QiB Qav QG Qaa QQ Qbe QaQ Qai QgV QaM Qac QaMx.
Import QbB ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ Qav QG Qaa QiB QQ QaQ Qdc QhI QaM Qdx QbB Qac QgG Qbd Qbe.
Import alist.
Import option.
Import QT QaQ QQ Qac QJ Qab Qbj QN QgG Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybk.
  Import Qbj Qdc Qb9 Qaa QOl QahB Qv0 QlG.
Import SourceSemantics.
Definition YgPV(p:prog 64):=match p with panLang.Call _ f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)|_=>false end.
Example ancestor_after_block_record:forallb(cut_entry YiI YgPV YwV)(functions guestAst)=true/\ YfA YiI YgPV YwV QG.entry_call=true/\ YfA YiI YgPV YwV YpM=false/\ forallb(YaD YgPV Qdc.writer_family)(functions guestAst)=true/\ excludes_site YgPV Qdc.writer_family Yup=true/\ forallb(YaD YgPV YRp)(functions guestAst)=true/\excludes_site YgPV YRp Yq9=true/\ YgPV Yaq=false/\YgPV(Seq Yq9 Ytm)=false/\YgPV YpM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgPW input ctxt s0 k s t lower bo off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YpM s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->evaluate(YpM,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros D start M B Prior Saved At Time Bo Small Run.
destruct(YS9 YgPV YpM start s lower ancestor_after_block_record M B Prior Saved At Time)as(b&initial&G&Located&Alloc&Path);rewrite Bo in G;injection G as<-.
destruct(YdVn input ctxt s0 k initial bo D M Located Alloc)as(bs&Older&Keep).
destruct(YdIy YgPV YpM start s lower ancestor_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydh s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yj t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(Ycuz en z bs(n2w 1) (bo+n2w off)%w v(Keep _ _ Path)eq_refl ltac:(rewrite Yq by(pose proof(w2n_lt h);lia);lia)Exec))end.
Qed.
End QbYH.
Module QbYI.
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
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QhA.
Import Qab.
Import QaX Qdy QaM QbXp Qak QJ QN QT.
Import alignment.
Import QaM.
Import Base.
Import QJ QT QN Qef QaX Qab.
Import finite_map alist.
Import QN QT QaH Qak QiB QaX Qa2 Qa7 Qbe QbX Qa9z QaT QaM QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qak QN QT QbXp QbYE.
Import Qdy QaX QJ Qdc QaM QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition allocation_route:=spine_route YFu Yae.
  End QbYI.
Module QbYJ.
Import Qab QaM.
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
Import Parameters SourceSemantics.
Import Qvy QbYH Qb33 QeT Qag Qqw QbY QaX QG QQ QN QT QJ Qai Qac QgG QY Qaj.
Import alignment.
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
Import QN QT QQ Qaj QaQ QiF Qef QJ Qnj Qai QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qaj Qdx Qha QbX Qagm QT QN QJ QiB QG QY QQ Qbe QaQ Qai QgV Qar QaM Qcc Qac QaMx.
Import Qag ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ QG QiB QY QQ QaQ Qdc QhI QaM Qaj Qdx Qac QgG Qag Qbe.
Import alist.
Import option.
Import QT QaQ QQ Qac QJ Qab QN QgG QY Qag Qv0 QmJ Qbj Qcc Qar Qdc.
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
Import QN QT QQ Qaj QaQ QiF Qef QJ Qnj Qai QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qaj Qdx Qha QbX Qagm QT QN QJ QiB QG QY QQ Qbe QaQ Qai QgV Qar QaM Qcc Qac QaMx.
Import Qag ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ QG QiB QY QQ QaQ Qdc QhI QaM Qaj Qdx Qac QgG Qag Qbe.
Import alist.
Import option.
Import QT QaQ QQ Qac QJ Qab QN QgG QY Qag QmJ Qbj Qcc Qar Qdc QOl QahB Qv0 QlG.
Import SourceSemantics.
Import Qb33 QbYH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgPX {F}(start s t:state 64 F)lower bo x:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YelY s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->evaluate(YelY,s)=(None,t) ->memory t x=memory s x.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(YdIy YelX YelY start s lower fresh_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
assert(A:YZ s).
{ eapply(Yld YelX start s YelY lower);try eassumption;try reflexivity;try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp&fp&sp&Ptr&Ord);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydh s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yj t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDu en z v x Ms Exec hp fp sp Ptr Ord ltac:(lia))as(next&P&O&Grow&Keep);exact Keep end.
Qed.
Theorem YgPY input ctxt s0 k s t lower x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YpM s ->lower<=clock s -> (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->evaluate(YpM,s)=(None,t) ->memory t x=memory s x.
Proof.
intros D start M B Prior Saved At Time Small Run.
destruct(YS9 YgPV YpM start s lower ancestor_after_block_record M B Prior Saved At Time)as(b&initial&G&Located&Alloc&Path).
destruct(YdVn input ctxt s0 k initial b D M Located Alloc)as(bs&Older&Keep).
pose proof(Small bs(Keep _ _ Path))as Bx.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ydh s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yj t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(Ycuz en z bs(n2w 1)x v(Keep _ _ Path)eq_refl Bx Exec))end.
Qed.
  Theorem YgPZ input ctxt s0 k initial lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Seq Yeb Yfs)initial ->lower<=clock initial ->exists b,reached QG.entry_call start YlK b/\ follows_route YewQ YlK b(Seq Yeb Yfs)initial/\ forall x bo,(forall p u v,YewT p=true ->reached YlK b p u ->reached QG.entry_call start p u ->evaluate(p,u)=(None,v) ->lower<=clock v ->memory v x=memory u x) -> (forall s bs,reached YlK b YpM s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->memory initial x=memory b x.
Proof.
intros D start M B U P Site Time.
destruct(YLH start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtS _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
exists b;split;[exact At|split;[exact Path|]].
intros x bo Sys Anc Bo Small.
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yx s=Yx t ->memory s x=memory b x ->memory t x=memory b x).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(YewW _ b initial _ _ _(fun s=>memory s x=memory b x)Same _ Way(proj2 system_effects_checked)C(reached_root _ _))eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq YlK=true)R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(YewV p Mark)as[->|[->|Early]].
- eapply YgPX;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
- exact(YgPY input ctxt s0 k s t lower x D M B U P Visit ltac:(lia) (fun bs H=>Anc s bs R H)Step).
- exact(Sys p s t Early R Visit Step ltac:(lia)).
Qed.
End QbYJ.
Module QbYK.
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
Import QG QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9.
Import ProtectedGlobal.
Import Qbd Qa3C Qak QgG Qdc Q4f.
Example address_allocation_after_record:forallb(cut_entry YiI(YfK "al_addrs")YwV)(functions guestAst)=true/\ YfA YiI(YfK "al_addrs")YwV QG.entry_call=true/\ YfA YiI(YfK "al_addrs")YwV YoR=false/\ forallb(YaD(YfK "al_addrs")Qdc.writer_family)(functions guestAst)=true/\ excludes_site(YfK "al_addrs")Qdc.writer_family Yup=true/\ forallb(YaD(YfK "al_addrs")YRp)(functions guestAst)=true/\excludes_site(YfK "al_addrs")YRp Yq9=true/\ (YfK "al_addrs")Yaq=false/\(YfK "al_addrs")(Seq Yq9 Ytm)=false/\(YfK "al_addrs")YoR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbYK.
Module QbYL.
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
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QhA.
Import Qab.
Import QaX QaM QbXp QJ QG QN QT.
Import alignment.
Import QaM.
Import Base.
Import QJ QT QN Qef QaX QG Qab.
Import finite_map alist.
Import QN QT QaH QG QiB QaX Qa2 Qa7 Qbe QbX Qa9z QaT QaM QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QN QT QbXp.
Import QaX QJ Qdc QaM QiZ.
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
Import QT QN QJ QbY Qdc QG.
Import alignment.
Import SourceSemantics.
Import QPM QaX QT QN QJ QbY Qdc QG QaP Qab QaM.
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
Import Parameters SourceSemantics.
Import Qvy QbY QaX QG QN QT QJ.
Import alignment.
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
Import QN QT QaQ QiF Qef QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ QiB QG Qbe QaQ QgV QaM QaMx.
Import ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ QG QiB QaQ Qdc QhI QaM Qdx Qbe.
Import alist.
Import option.
Import QT QaQ QJ Qab QN Qdc.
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
Import QN QT QaQ QiF Qef QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI Qdx Qha QbX Qagm QT QN QJ QiB QG Qbe QaQ QgV QaM QaMx.
Import ProtectedGlobal Qdc.
Import words alignment.
Import QT QN QJ QG QiB QaQ Qdc QhI QaM Qdx Qbe.
Import alist.
Import option.
Import QT QaQ QJ Qab QN Qdc.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import ProtectedGlobal.
Import QaM Qwt QG Qlc QiZ QCF Quj QAR.
Import FrameIterationWork Qa3.
Import QCl QbY.
Import QaX.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import ProtectedGlobal.
Import QaM Qwt QG Qlc QiZ QCF Quj QAR.
Import FrameIterationWork Qa3.
Import QCl QbY QaX QaYF QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QG QJ.
Import extra.
Import QbY QaX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QG QJ.
Import lemmas.
Import QPM QbY QaP QaQ QaX.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG.
Import words.
Import Qdc QiZ.
Import lemmas.
Import panProps.
Import Parameters.
Import QaYF QaQ.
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
Import QG QJ QaX QN QT.
Import ProtectedGlobal.
Import Qa3C Qdc Qvy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
    Definition YgPa {F}(start:state 64 F)lower:=forall p u v be,YewT p=true ->reached QG.entry_call start p u ->FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->evaluate(p,u)=(None,v) ->lower<=clock v ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w.
End QbYL.
Module QbYM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qe0 Qiz QiC Qag1 QbXj Qae QN QT QQ QJ QaA Qar QPM QbY QaP QaQ Qad QaX QaB QUi Qbl QaO QaZ QbXo QaGT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition heads:=match Ycpj with Seq a(Seq b(Seq c(Seq d(Seq e _))))=>[a;b;c;d;e] |_=>[]end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0)end.
Local Example prefix_shape:Ycpj=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1)) (Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq Yby9 YbyB)))).
Proof. vm_compute. reflexivity. Qed.
Local Lemma environment_route:YdRW Ycpr Ypi YAn.
Proof. unfold Ycpr;repeat first[apply YdRZ|apply YdRX;[reflexivity|vm_compute;reflexivity|]]. Qed.
  Theorem YgPb {F}(s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(before_mark(Ylo "execute_block")Ypi,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\Yn t(Yac hp(n2w 120)) /\w2n hp+120<=w2n(Yac hp(n2w 120)).
Proof.
intros M P O Run.
change(evaluate(Seq panLang.Skip(Seq YavG(Seq Ycpf Ycpj)),s)=(None,t))in Run.
destruct(Ya5 _ _ _ _ Run)as(i&S&R);rewrite evaluate_eqn in S;injection S as<-.
destruct(Ya5 _ _ _ _ R)as(b&Alloc&Rest).
destruct(Ya5 _ _ _ _ Rest)as(c&Clear&Writes).
destruct(Ycpe s b hp fp sp M P O Alloc)as(B&Pb&_&Fit&_).
assert(Mb:=YI _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 120)));lia).
pose proof(YI _ _ _ _ Clear Mb)as Mc.
destruct(YbP _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&sh&val&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y9D b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(lia)Body)as(G&_).
assert(Gc:globals(set_locals(locals b)mid)=globals b)by exact G.
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(rewrite Gc;exact B).
rewrite prefix_shape in Writes.
destruct(YgON _ _ 0 _ _ hp ltac:(lia)Mc Bc Room Writes)as(d1&W1&M1&L1&G1&_).
destruct(YgON _ _ 8 _ _ hp ltac:(lia)M1 ltac:(rewrite G1;exact Bc)Room W1)as(d2&W2&M2&L2&G2&_).
destruct(YgON _ _ 16 _ _ hp ltac:(lia)M2 ltac:(rewrite G2,G1;exact Bc)Room W2)as(d3&W3&M3&L3&G3&_).
destruct(YgON _ _ 24 _ _ hp ltac:(lia)M3 ltac:(rewrite G3,G2,G1;exact Bc)Room W3)as(d4&W4&M4&L4&G4&_).
destruct(Ya5 _ _ _ _ W4)as(u&Put&Tail).
pose proof(proj2(Ybr _ _ _ _ Put))as Gu.
assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord hp))by(rewrite Gu,G4,G3,G2,G1;exact Bc).
destruct(YbyG F u t hp(YI _ _ _ _ Put M4)Bu Room Tail)as(Gt&_).
assert(All:globals t=globals b)by(rewrite Gt,Gu,G4,G3,G2,G1;exact Gc).
split;[rewrite All;exact B|split;[unfold Yn;rewrite All;exact(proj1 Pb)|exact Fit]].
Qed.
  End QbYM.
Module QH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qaj Qbw Qav Qe0 QeI Qmf Qiz Qi7 Qag1 Qag5 Qag3 Qag4 QaZL Qag8 Qafe Qafd Qag7 QbXj QbXk QbXn QbXi Qbs Qg1 Qaq Qhp Qah Qaw Qan QZ Qae QN QT QU QQ Qac QG QJ Qak QaA Qar QPM QbY QbW QaI QaP QaQ QaS Qaa Qad QaX Qep QaB QcA QeT Qai QbXo Qgn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import QT QN Qae Qad QaB QQ.
Import list.
Import QJ Qag QmQ Qav Qqp Qdc QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qak Qd4 Qc1 Qeq QdD Qaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU QaS Qeq QdD ProtectedGlobal Qbz Qav.
Import Parameters.
Import Qa6 QbW QbG Qg8 QaA Qak Qaj QQ Qbw Qdi QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QcW Qfq QaT Qaa Qbs QG.
Import lemmas.
Import Qaw QZ QU Qaa Qan Qmf QeI QbW QaB Qc1 QkH Qjp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qag Qa6 QaE QQ Qaf QJ Qg8 QaS QbG QbW QN QG Qbz Qdi Qae Qak QaA Qad.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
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
Import QN QT QU QQ Qaj Qdb QaQ Qad Qaa QiF QgO Qef QJ Qaf Qnj Qai QbG QG Qha QgV Qae Qkb Qab QaS.
Import alignment.
Import QiP QaT QaB Qag QZ Qac QcA QaM Qar Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa6 QJ Qaf Qaq Qav QG Qg1 Qdb Qaj QT QN QU Qbs QZ QaX QaZI.
Import SourceSemantics.
Import Qan Qae Qad Qah QbYM Qjp QeA Qfq QaE QaZI QcA Qaj QeT Qag QeI Qbz Qc1 QkH Qa6 Qqp Qdc Qd4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YgPc input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->exists bs stop,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\Yn st stop/\w2n bs+80<=w2n stop.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0)by exact(YkD _ _ _ _ Returned).
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcSq _ _ _(path_mapped _ _ _ _ M E) (YbLb input ctxt s0 k D _ E)Run)as(base&stop&B&_&H&_&Lo&_).
exists base,stop;split;[exact B|split;[exact H|exact(proj1 Lo)]].
Qed.
Example header_observer_checked:List.forallb(YaD Ycx6 YI1)(functions guestAst)=true/\ List.forallb(YaD Ycx6 Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YgPd {F} a b(s u:state 64 F):code s=Yi ->Ycx6(Seq a b)=false ->excludes_site Ycx6 YI1 a=true ->reached(Seq a b)s Yy7 u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yy7 u.
Proof.
intros C Off Clean Path;assert(Mark:Ycx6 Yy7=true)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 header_observer_checked)_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
  Theorem YgPe {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yy7 u ->Yn u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached Yy7 u p st ->FLOOKUP(globals st)YaF=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry Yy7 u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YgPd YgO _ entry u(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YgPd YnI _ a u(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YgPd Yn3 _ b u(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YgPd mpt_ssz_start _ c u(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YgPd YD5 _ d u(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTu(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&_&_&_).
assert(Within:keeps_key YaF YsS Yy7=true)by(vm_compute;reflexivity).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YkB(YlB(w2n buf+64))u).
{ refine(Yom YGr e(w2n buf+64)Ce _ Ycx6(proj2 header_observer_checked)Marks Writes Floor Yy7 u T5 eq_refl).
intros q y args Visit Here;pose proof(YaR _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yn in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yaf _ _ Closed _ _ _ _(YN _ _(proj1 M)_ _ Path)Within Visit)).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Example location_keys_checked:forallb(Qag.entry_ok sk_key YdE)(functions guestAst)=true/\ forallb(Qag.entry_ok(strlit "journal")YdE)(functions guestAst)=true/\ forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true/\ forallb(Qag.entry_ok YaF YsS)(functions guestAst)=true/\ forallb(Qag.entry_ok Yiu YNl)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma environment_route:YdRW Ycpr Ypi YAn.
Proof. unfold Ycpr;repeat first[apply YdRZ|apply YdRX;[reflexivity|vm_compute;reflexivity|]]. Qed.
  Definition YgPf {F}(before:state 64 F)(a:word 64):=w2n YG<=w2n a/\ (forall ws,FLOOKUP(globals before)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a) /\ (forall buf,FLOOKUP(globals before)YaF=Some(ValWord buf) ->w2n buf+64<=w2n a) /\ (forall key,FLOOKUP(globals before)sk_key=Some(ValWord key) ->w2n key+64<=w2n a) /\ (forall log,FLOOKUP(globals before)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n a) /\ (forall bs,FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n a).
Theorem YYO input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall before,reached QG.entry_call start YpB before ->lower<=clock before ->exists be hp,FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\Yn before hp/\w2n(be+n2w 32)%w+8<=w2n hp/\ Yis start(be+n2w 32)%w/\YgPf before(be+n2w 32)%w.
Proof.
intros D start Prior Saved before A Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YdRq start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
destruct(YdQx start en(proj1 M)En)as(h2&bindings&rt&To2&Act&Eq).
destruct(YdQu input ctxt s0 k h2 D To2)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdRn input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront&Gap&SiDigit&Keys).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo1 h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act Ar)as(_&Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:Ya e(strlit "si")si)end.
{ unfold Ya;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(YgOB input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(Yas _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))as(-> &st&raw&Rst&Raw&Hst&W&Fl).
destruct(YgNk start st(proj1 M)Rst)as(en3&si3&pl3&raw3&En3&Si3&P3&R3&Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YdQx start en3(proj1 M)En3)as(h3&ls3&rt3&To3&Act3&Eq3).
pose proof(YgOF start h3 h2(proj1 M)To3 To2)as ->.
destruct(Yo1 h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act3 Ar)as(_&Bd3);subst en3;subst ls3.
unfold Ya in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold Yl in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YgOG input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' &R' &FrontRaw&G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:YaJ(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(YdRe start resumed before(hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcxD start v Yn2 M Base(YHD _ _ D)eq_refl Root)as(ws&HpW&Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(YdRg input ctxt s0 k v before(hdr+n2w 40)%w(w2n(hdr+n2w 24)%w)D Root Next Arenas Floor(ex_intro _ ws(conj Wv WsLow)))as(env&E&Rest&Ae&Words).
destruct(YdRk start env before(hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab&_).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w(N.le_refl _)ltac:(lia)ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia)ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(YctX start env lower M Base Prior Saved E ltac:(pose proof(Yas _ _ _ _ Rest);lia))as(hp&fp&sp&P&O).
destruct Ae as(ptr&Pp&Lo&_);rewrite(proj1 P)in Pp;injection Pp as<-.
destruct(environment_route _ env before(proj1 Me)Rest)as(t&Path&Tail).
pose proof(YdD _ _ _ _ _ Path)as At.
pose proof(YdRi t before(YN _ _(proj1 Me)_ _ At)Tail)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Me)Path))as(last&Run&Mg).
destruct(YgPb env last hp fp sp Me P O Run)as(Be&Ht&Grow).
unfold Yn in Ht;rewrite(f_equal snd Mg:globals last=globals before)in Be,Ht.
assert(HpLim:w2n hp<=scratchStart)by exact(proj1(proj2 O)).
assert(Off:w2n(hp+n2w 32)%w=w2n hp+32)by(apply Yq;change scratchStart with 2952790016 in HpLim;change(dimword 64)with 18446744073709551616;lia).
  pose proof(YN _ _(proj1 M)_ _ To2)as C2.
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked) (proj1 M)To2)as(sti&Reach&Route).
pose proof(YN _ _(proj1 M)_ _ Reach)as Cst.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ sti h2(proj1 header_scan_checked) (proj1(proj2 header_scan_checked))Cst Route))as(mid&RunB&MgB).
pose proof(YgH _(@Yh3 _)_(proj2(proj2 header_scan_checked))_ _ _ Cst RunB)as MgS.
assert(Gh:globals h2=globals sti)by(change(snd(Yx h2)=snd(Yx sti));rewrite<-MgB,MgS;reflexivity).
destruct(Yyj start sti M Base Reach)as(buf&log&stop& (Sk&J&_&Ps) &Gbl&Glog&_).
destruct(YgPc input ctxt s0 k sti D Reach)as(bs&stop' &Bs&Ps' &Gbs).
unfold Yn in Ptr,Ps';rewrite Gh in Ptr;rewrite Ptr in Ps,Ps';injection Ps as<-;injection Ps' as<-.
destruct(YgPe start h2 hdr M Base To2 ltac:(unfold Yn;rewrite Gh;exact Ptr))as(nib&Gnib&Nk).
pose proof(Nk _ _(reached_root _ _))as N2.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
  assert(Carry:forall key allowed val,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed YgG=true ->keeps_key key allowed Qhp.constructor_tail=true ->FLOOKUP(globals h2)key=Some val ->FLOOKUP(globals before)key=Some val).
{ intros key allowed val Cl K1 K2 V.
rewrite(proj2(Yaf _ _ Cl _ _ _ _(YN _ _(proj1 M)_ _ Resume)K2 To)).
change(FLOOKUP(globals fin)key=Some val).
rewrite(Yao _ _ Cl(YgG,_) (YN _ _(proj1 M)_ _ En)K1 _ _ Whole);exact V. }
assert(SkB:FLOOKUP(globals before)sk_key=Some(ValWord buf))by(apply(Carry _ _ _ CSk);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Sk]).
assert(JB:FLOOKUP(globals before)(strlit "journal")=Some(ValWord log))by(apply(Carry _ _ _ CJ);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact J]).
assert(BsB:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(apply(Carry _ _ _ CBs);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Bs]).
assert(NB:FLOOKUP(globals before)YaF=Some(ValWord nib))by(apply(Carry _ _ _ CNib);[vm_compute;reflexivity|vm_compute;reflexivity|exact N2]).
assert(WB:FLOOKUP(globals before)Yiu=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ CWs _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yiu YNl Yn2=true)Next));exact Wv. }
  clear - Be Ht Off Grow SiDigit SiFront Gap Low Room WsLow Slot Top Lo Gnib Gbl Glog Gbs WB NB SkB JB BsB.
exists hp,(Yac hp(n2w 120));split;[exact Be|split;[exact Ht|split;[rewrite Off;lia|split]]].
{ intros w Hw;pose proof(SiDigit w Hw);rewrite Off;lia. }
unfold YgPf;rewrite !Off;split;[lia|split;[intros w Hw;rewrite WB in Hw;injection Hw as<-;lia|split;[intros w Hw;rewrite NB in Hw;injection Hw as<-;lia|split;[intros w Hw;rewrite SkB in Hw;injection Hw as<-;lia|split;[intros w Hw;rewrite JB in Hw;injection Hw as<-;lia|intros w Hw;rewrite BsB in Hw;injection Hw as<-;lia]]]]].
Qed.
End QH7.
Module QbYN.
Import QaI Qac Q9n QH7 Qcb Qah Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qai QfF QaH Qab QN QT QJ QQ QG Qag Qaz Qcd Qa6 Qbz Qb8 QaB QSa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgPg args sys input ctxt s0 k b lower bo arr pl rows n bs cell be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->YbR b bo arr pl rows n bs cell ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->Yvc args b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->w2n(YE bs)+64<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YYp start b lower M(Yaa _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_&Loc).
rewrite BeB,Be in Name;injection Name as<-.
intros(vs&fn&ls&rt&_&_&Es)Root.
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
destruct location_keys_checked as(CSk&_).
rewrite(proj2(Yaf _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key YdE YpB=true)ToB))in Sk.
exact(proj1(proj2(proj2(proj2 Loc)))_ Sk).
Qed.
End QbYN.
Module QbYO.
Import Qaz QnJ Qau.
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
Import QbNd QFa QbOa QZ QT Qag QZl QRA QKZ QazB QazA QD2 QKm QzU Qvo QaF Qaa Qap QazD Qzs QaE Qaxd QQ Qbc Qac Qai Qb4 Qct Qaf Qc4 QJ Qaj QY Qaxc QN QG QaT QdB Qazg QbO7 QbO6.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Definition YgPh(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder fence first:Prop:=exists kb,FLOOKUP(globals(Y7U start))YeE=Some(ValWord kb) /\ w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\ (forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory s a).
Theorem YgPi input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec -> (forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab) ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t/\YgPh start s t bs pl rows n bo arr tx log builder fence first/\(forall a,YD tx 72 a \/YD fence(w2n first-w2n fence)a ->memory t a=memory s a) /\Ya9 t ev rec.
Proof.
intros D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeWY input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s y/\forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory y a=memory s a).
assert(KeepTx:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords(Pair&Old);split.
- refine(Yfww s x y bs pl rows n bo arr tx log builder msg fence first Pair _).
destruct Frame as[Eq|(Mx&Dm&Byte&Keys&Idx)].
+exact(Yfwx x y bs pl rows n bo arr tx log builder msg fence first Eq).
+exact(Yfwv x y bs pl rows n bo arr tx log builder msg fence first Mx Before After Dm Byte Keys Idx LowWords).
- intros i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Offset as(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YD in Cell.
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ destruct Result as(Rt& (Pt&Same) &StackT).
split;[exact Rt|split;[exact Pt|]].
split;[exists kb;exact(conj Init(conj(proj1 Order)(conj KeyGap Same)))|split;[|exact StackT]].
intros a W;apply Same;exact(YfyY bs pl rows n bo arr tx log builder fence first kb a ltac:(lia)Before KeyGap After TF W). }
refine(Yfvr Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiU s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YfyZ start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Py&Fields&St).
split;[exact Ry|split;[|exact St]].
split;[exact(Yfww s h y bs pl rows n bo arr tx log builder msg fence first(Yfwx s h bs pl rows n bo arr tx log builder msg fence first Eq)Py)|].
intros i Offset;rewrite Fields by exact Offset;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s).
Qed.
Theorem YgPj input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->Ycs s ->Yb7 s tx ->YbF s msg ->Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t/\YgPh start s t bs pl rows n bo arr tx log builder fence first/\Ycs t/\Yb7 t tx/\YbF t msg.
Proof.
intros D start main M Base Sys Path Time U P After(ev&rec&Fr&Lim&Gap&Stack)Fields Warm(prior& (rn&L&Facts) &Bound)Fetch Run.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot.
pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YgPi input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo L D M Base Sys Path Time U P After Fr Gap Lim Stack Floor(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch Run)as((next& (c&Post) &End) &Pair&Saved&Same&Final).
split.
2:{ split;[exact Pair|split;[exact Saved|]].
split;[exists ev,rec;exact(conj Fr(conj Lim(conj Gap Final)))|].
pose proof Post as(_&_&_&_& (hp&_&_&_&_&_&_&_&TF&FM&MF&FH&_) &_).
pose proof(w2n_lt hp).
split.
- apply(Yic s t tx Fields);intros spec In;apply Same;left.
pose proof(YMI spec In);unfold YD;rewrite Yq by lia;lia.
- refine(Ysb s t msg ltac:(lia)_ Warm).
intros a In;apply Same;right;unfold YD in*;lia. }
exists next;split;[exists c,L;exact Post|exact End].
Qed.
End QbYO.
Module QbYP.
Import Ast.
Import SourceSemantics.
Import Qb8p Qb8q QG QJ QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Q1J QbYO QzF Qb5X Qaa.
Open Scope N_scope.
Theorem YgPk input ctxt s0 k p(sys:state 64 HostMemory.HostMemory)head s t bs pl rows n bo arr tx log builder fence first cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p head ->YOT start pl ->Y8v sys bo arr pl rows n bs cell ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) -> (forall a,Yf0k head bs pl bo a ->memory s a=memory head a) ->YgPh start s t bs pl rows n bo arr tx log builder fence first ->forall a,Yf0k head bs pl bo a ->memory t a=memory head a.
Proof.
intros D start Sys At Low((_&_&PL&_) & (idx&hp&key&j&hdr&tab&_&_&J&_&_&_&End&BA&_) &_)Journal Earlier(kb&Init&Bs&Key&Saved).
rewrite Journal in J;injection J as<-.
specialize(Low kb Init).
pose proof(w2n_lt arr).
intros a E;rewrite<-(Earlier a E);apply Saved.
destruct(Yf0l head bs pl rows n log bo arr builder tx a ltac:(lia)ltac:(lia)E)as(b&len&R&W).
assert(Away:w2n kb+32<=w2n a/\(w2n a+8<=w2n bs \/w2n bo<=w2n a)).
{ destruct E as[E|(_&Below&_&Work&_)].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- pose proof(proj2(proj1(Yf0i input ctxt s0 k sys p head a D Sys At)Work)kb Init);lia. }
split;[right;lia|split;[lia|split;[lia|]]].
exists b,len;split;[left;left;exact R|exact W].
Qed.
End QbYP.
Module QbYQ.
Import panLang.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QbSF Qgl QU QsB Qcs QfD Qlx QcO Qcm FrameIterationWork Qa3 QaP QQ Qb7 Qac QaC QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition YgPl {F}(x y:state 64 F):Prop:=exists mid fin ep en z,reached YR x Ybo mid/\Yj mid=Yj x/\ Ya mid(strlit "done")(n2w 1) /\evaluate(Ybo,mid)=(None,fin) /\ ~Ya fin(strlit "go")(n2w 0) /\y=YcX x fin(strlit "done") /\ evaluate(epilogue_call,mid)=(None,ep) /\eval ep Yl5=Some(ValWord(n2w 0)) /\ reached Ybo mid Ygx ep/\evaluate(Ygx,ep)=(None,fin) /\ Yj en=Yj ep/\reached Ygx ep Qcs.finish_body en/\ ((exists rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) /\Yj fin=Yj z) \/ (exists exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\ exists h u,Yj h=Yj z/\evaluate(Yyh,h)=(None,u) /\Yj fin=Yj u)).
Theorem continuing_cleanup {F}(x y:state 64 F)j:mapped x ->evaluate(YR,x)=(None,y) ->Yam Yap y=true ->YbS x y j ->YgPl x y.
Proof.
intros M Run Next(mid&fin&work&Sel&Done&Same&End&_).
assert(At:reached YR x Ybo mid).
{ change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Yex Ybo)).
eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Sel)]. }
assert(Eq:y=YcX x fin(strlit "done")).
{ change(evaluate(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Yex Ybo),x)=(None,y))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Yex,?st)]=>change(evaluate(Yex,st)=(None,mid))in Sel end.
rewrite Sel,End in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;now injection Run. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Eq in Next;destruct(Yfo _ Next)as(w&Guard&Pos&_).
pose proof(YcJ x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity. }
destruct(YeuV mid fin Done End)as(ep&_&Epi& [(Stop&_)|(Test&Arm&Eval)]);[contradiction|].
destruct(Yg9P ep fin(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Arm)Eval)as(en&z&Frame&Visit&Exit).
exists mid,fin,ep,en,z;do 12(split;[assumption|]);exact Exit.
Qed.
End QbYQ.
Module QbYR.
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
Import QZ QT Qag QU QTf QgH QdX Qcu QaF Qaa QbQ Qap QaG QaV QQ Qbc Qay Qct QJ Qab Qgz QN QJ8 QbFv Qao QfP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Lemma YgPm {F} (op:N) (Kind:List.In op YfZl)main(start a out:state 64 F)ev rec watch:Ya9 a ev rec ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yfq ev rec watch ->let Q:=fun y:state 64 F=>memory y watch=memory a watch/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->memory y watch=memory a watch) ->evaluate(Yz,a)=(None,out) ->YF out ev/\memory out watch=memory a watch.
Proof.
intros Live Site Fetch M Fe Gap Hand Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(conj Ez Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Words watch Hand);exact Qz.
Qed.
Definition Y9T(ev x:word 64):=x=(ev+n2w 112)%w \/w2n ev+280<=w2n x.
Lemma YgPn {F} main(start s t:state 64 F)ev rec:Ya9 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh guestFn_op_selfdestruct)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_selfdestruct,h)=(r,y) ->Yah r ->forall x,Y9T ev x ->memory y x=memory s x) ->evaluate(Yz,s)=(None,t) ->YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Body Run.
assert(Watch:forall x,Y9T ev x ->YF t ev/\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A&W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold Y9T in Where;destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
exact(YgPm 255(or_intror(or_introl eq_refl))main start s t ev rec x St Site Fetch M Fr Gap Hd(fun h y r Hit Eq Eval Good=>Body h y r Hit Eq Eval Good x Where)Run).
Qed.
End QbYR.
