From Candidate Require Import ProofBatch0084 ProofBatch0062 ProofBatch0086 ProofBatch0095 ProofBatch0096 ProofBatch0054 ProofBatch0000 ProofBatch0035 ProofBatch0001 ProofBatch0045 ProofBatch0055 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0057 ProofBatch0005 ProofBatch0015 ProofBatch0047 ProofBatch0004 ProofBatch0092 ProofBatch0056 ProofBatch0058 ProofBatch0082 ProofBatch0036 ProofBatch0066 ProofBatch0043 ProofBatch0085 ProofBatch0077 ProofBatch0083 ProofBatch0063 ProofBatch0024 ProofBatch0016 ProofBatch0009 ProofBatch0007 ProofBatch0067 ProofBatch0003 ProofBatch0091 ProofBatch0027 ProofBatch0081 ProofBatch0094 ProofBatch0090 ProofBatch0074 ProofBatch0013 ProofBatch0011 ProofBatch0018 ProofBatch0022 ProofBatch0034 ProofBatch0041 ProofBatch0037 ProofBatch0006 ProofBatch0019 ProofBatch0089 ProofBatch0073 ProofBatch0044 ProofBatch0093 ProofBatch0080 ProofBatch0088 ProofBatch0020 ProofBatch0076 ProofBatch0079 ProofBatch0071 ProofBatch0072 ProofBatch0064 ProofBatch0059 ProofBatch0046 ProofBatch0078 ProofBatch0075 ProofBatch0026 ProofBatch0051 ProofBatch0065 ProofBatch0030 ProofBatch0012 ProofBatch0028 ProofBatch0061 ProofBatch0025 ProofBatch0070 ProofBatch0038 ProofBatch0039 ProofBatch0052 ProofBatch0053 ProofBatch0069 ProofBatch0049.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QbDd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaLU QGw QciK Qas QT QU Qa4g Qape Qan Qaj Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qaw7 QKZ.
Theorem YgLC input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yfe ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Key0 Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by exact(YCQ ex en _ _ _ Key0 eq_refl eq_refl eq_refl).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj2(YaSV input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as CacheZ.
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(Yf3j en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
refine(Ygn ex en ef tx msg(Ygl ex en tx msg eq_refl)_).
refine(Ygn en z ef tx msg CacheZ _).
refine(Ygn z en2 ef tx msg(Ygl z en2 tx msg eq_refl)_).
refine(Ygn en2 z2 ef tx msg Cache2 _).
refine(Ygn z2 last2 ef tx msg(Ygl z2 last2 tx msg Final)_).
exact(Ygl last2 ef tx msg(eq_trans Ft1 Ft2)).
Qed.

Theorem YdO2 input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yfe ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr High Fit Run.
exact(YgLC input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge RM C Idx Order Addr(or_introl(conj High Fit))Run).
Qed.
End QbDd.

Module QcZZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaLU QGw QciK Qas QT QU Qa4g Qape Qan Qaj Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QbDd.
Theorem YfV7 input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yfe ex ef tx msg.
Proof.
intros D start Sys Visit.
exact(YdO2 input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target
D(Qaa.Yn _ _ _ _ _ _ Sys Visit)).
Qed.
End QcZZ.

Module Qdul.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaLU Q0R Qduj QaVf Qduk QaTN QcZZ QaIq Qxu QLx QbDc Qas QT QU Qm7 QhS Qan Qga QZ QbQ Qaj Qxp QaV QQ Qa6 QbS Qab Qai QJ QaW Qac Qag Qbs Qaa QN Qa04 QG Qet Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem Yh99 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YFx bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\YFx bs pl rows n bo arr tx log builder msg fence first h t /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2 fb h ev(strlit "warm_after_charge") /\Yy2 fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzS u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\YFx bs pl rows n bo arr tx log builder msg fence first h u /\(Ydp h ev ->Yhd h u ev rec) /\
evaluate(YzS,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(Yh9A input ctxt s0 k YyH h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Root Buf Bh U P Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(Yh9J start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval RowsX)as RowsY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaN _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YfV7 input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body)as RecZ.
destruct(Ya2A input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
pose proof(Y0d bs pl rows n bo arr tx log builder msg fence first h en z
(YasY bs pl rows n bo arr tx log builder msg fence first h y en Frame RowsY)
(conj(proj1(proj2(proj1(proj2(proj2 Bz)))))RecZ))as RowsZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(Ybi5 input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydp h ev ->Yhd h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start YcX dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yrr start dx C Inside)as(amount & Arg & Small).
pose proof(YX4 start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Ymo h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yph h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(YfT h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YasY bs pl rows n bo arr tx log builder msg fence first h z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End Qdul.

Module Qdum.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QaLU QavQ Q0R Q7K QbDc Qom Qasy QeL QT Qon Qbex QbQ QaV Qbr Ql3 QQ QbS Qer Qab Qcf Qao QJ Qbv Qag QN QkW Qet Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma Yh9r {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
YFx bs pl rows n bo arr tx log builder msg fence first h x ->panSem.code x=Yi ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\Yab z ev /\YFx bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows Cy(N & J & LF & LH)Buf Span En Body Flow.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yboi x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(Ybjy bs pl rows n bo arr tx log builder msg fence first h x z(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yak8 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YQG x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma YiaB {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
YFx bs pl rows n bo arr tx log builder msg fence first h x ->mapped x ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->
Ya0 z ev rec /\YFx bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows M B Buf Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\Yab u ev /\YFx bs pl rows n bo arr tx log builder msg fence first h u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & G);exact(conj(Y2J h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yej s t ev E Fp)(Ybjy bs pl rows n bo arr tx log builder msg fence first h s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yh9r u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I & _ & K).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(YOQ h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(YbNA bs pl rows n bo arr tx log builder msg fence first copy_pc h y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End Qdum.

Module Qdun.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaLU QcZZ QaIq QT QU Qan QZ Qa6 QbS Qai Qcf QJ QaW QN QG Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem Ylc9 input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 en ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
let Rows:=YFx bs pl rows n bo arr tx log builder msg fence first o in
Rows en ->Ya0 z ev rec /\Rows z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Rows Pre.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(YaJ _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

destruct(YbEk input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & Post & _) & _).
split;[exact Stack|].
refine(Y0d bs pl rows n bo arr tx log builder msg fence first o en z Pre(conj Post _)).
pose proof(YaN _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YfV7 input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge R Cache Idx Order Key Hi Fit Run).
Qed.
End Qdun.

Module Qduo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY QaLU QYm QavQ QbDc Qasz Qbgi Qas QeL QT QU Qke Qm7 Qau Qan QZ Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ Qa6 QbS Qer Qab Qai Qcf QJ QeR Qaa QN QkW QG Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yd71 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
let Rows:=YFx bs pl rows n bo arr tx log builder msg fence first h in
(ext=true ->forall en z v aa ak,
reached main sys(Yz7 ext)en ->Y7 en ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->
Rows en ->Ya0 z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(Ybjy bs pl rows n bo arr tx log builder msg fence first h h t Done Init)|apply(YasY bs pl rows n bo arr tx log builder msg fence first h l1 t F1)].
pose proof(Ybjy bs pl rows n bo arr tx log builder msg fence first h h u1 Keep1 Init)as Rows1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(YasY bs pl rows n bo arr tx log builder msg fence first h l2 l1 F2).
pose proof(Ybjy bs pl rows n bo arr tx log builder msg fence first h u1 u2 Keep2 Rows1)as Rows2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(Ybjy bs pl rows n bo arr tx log builder msg fence first h u2 l2 Done Rows2)|apply(YasY bs pl rows n bo arr tx log builder msg fence first h l3 l2 F3)].
pose proof(Ybjy bs pl rows n bo arr tx log builder msg fence first h u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YbNA bs pl rows n bo arr tx log builder msg fence first chg h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(YbNA bs pl rows n bo arr tx log builder msg fence first chg h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(Y0d bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4
(conj(proj1(proj2(proj1(proj2(proj2 B5)))))
(Yfso u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5(proj1(proj2(proj1(proj2(proj2 B5))))))))as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YasY bs pl rows n bo arr tx log builder msg fence first h last l3 Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(Yz7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YasY bs pl rows n bo arr tx log builder msg fence first h u5 en eq_refl Rows5).
assert(HZ:Ya0 z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(Y0d bs pl rows n bo arr tx log builder msg fence first h en z RowsE
(YaSV input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(proj1 RowsE))). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(YbNA bs pl rows n bo arr tx log builder msg fence first T h u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhF z u6 ev rec eq_refl(proj1 HZ))Tail Lf
(YasY bs pl rows n bo arr tx log builder msg fence first h z u6 eq_refl(proj2 HZ))).
Qed.
End Qduo.

Module QctI.
Import Qdun QVG.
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
Import QjY QaLU Qduo QavQ QbDc QaVi QT QU QeO Qan QaK Qap Qaj QaV Qp1 QdN QQ Qa6 QbS Qbp Qgf Qab Qai QaH Qcf QJ QaW Qac Qag Qni QiU Qaa QN QEZ QG Qay.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Yg7r {F} main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=YFx bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Q y /\Ya0 y ev rec) ->
evaluate(Yz,a)=(None,out) ->Q out.
Proof.
intros Byte Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x /\Ya0 x ev rec ->Q y /\Ya0 y ev rec).
{ intros x y SF(I & St);split;[exact(YasY bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(YhF x y ev rec(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z /\Ya0 z ev rec).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz & Sz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(YasY bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(Ycyi bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros addr Hi;apply Words;lia.
Qed.

Theorem Yd7f input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
YFx bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(Yg7r main sys s t ev rec op bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(Yahk bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yab4 input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
}
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[|exact(proj1 Ly)].
refine(Y0d bs pl rows n bo arr tx log builder msg fence first s h y(Yahk bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)_).
destruct Kind as[->|[->| ->]].
- exact(Yd71 input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- exact(Yd71 input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- refine(Yd71 input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(Ylc9 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body Rows).
Qed.
End QctI.

Module QcG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY QaLU Qdul Qa4j Qa5u Q7K Qdum QctI QbDc QT Qke Qan QaK QaE QbQ Qaj Qm4 QaV Qp1 QdN Qeg QQ Qa6 QbS Qbp Qgf Qab Qai Qcf Qao QJ QaW Qac Qag Qaa QN QG Qet.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YiG1 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU h ->Yab h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YFx bs pl rows n bo arr tx log builder msg fence first h h ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\YFx bs pl rows n bo arr tx log builder msg fence first h y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(Yh99 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site Time Order Bh Live Floor U V Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yab v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y49 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y6A h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YiaB u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(YhF last y ev rec(f_equal(@Yx _)Frame)St)(YasY bs pl rows n bo arr tx log builder msg fence first h last y Frame Cl)).
Qed.

Theorem Yesf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU s ->Yab s ev ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->
YFx bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(Yg7r main sys s t ev rec 60 bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
pose proof(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_ & Ih).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(Yahk bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(Yej s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YD(Yl s)child);rewrite <-Eq;exact A. }
destruct(YiG1 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Ch0 Run Good)as(Stack & Ry);exact(conj(Y0d bs pl rows n bo arr tx log builder msg fence first s h y
(Yahk bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)Ry)Stack).
Qed.
End QcG7.

Module QctJ.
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
Import QI4 QL4 QY Qel Qjf QeJ QaK QZ QaE QRg Qsg QhE QQ QbS Qbp Qx9 QcO QJ QN QG Qk5 Qr9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.



Lemma Ykgy(op:word 8):
Yabi op ->
Ypr(w2n op)=true \/w2n op=53 \/exists c,w2n op=YED c.
Proof.
intros[Static|[Push|[Swap|[Data|[Jump|(e & Ex)]]]]];[ | | |now right;left|now right;right|].
all:left;unfold Ypr,Y9n,YaJl.
- do 3(apply orb_true_iff;right);exact Static.
- apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- rewrite Ex;destruct e;reflexivity.
Qed.

Lemma YeGo input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
(w2n op=53 \/exists c,w2n op=YED c) ->
eval a Yan=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->
YD out ev /\Yj out ev 112=Yj a ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
Proof.
intros D start Site Test Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(proj1 Live)as Sx.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(x:=(ev+n2w 112)%w).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:Ydo a out ev rec /\memory out x=memory a x).
{ destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R & Fn).
exact(conj(Yamj input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(Ybu5 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YbDC input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))
Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(Yaj2 c a out ev rec Fetch M Fe Gap Sx Call)
(YbIR c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
destruct Post as((Wo & Obs) & Ptr).
split;[exact(proj1(proj1 Wo))|split;[exact Ptr|]].
intros addr High;apply Obs;split;[right;exact High|intro E;subst addr;lia].
Qed.
End QctJ.

Module QbGK.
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
Import QcH Qakg Qf3 Q1H QbGD QY QoU Qf7 QaE QaD QsS QqM QeX QN Qaq Qad Qbo.
Import Qa05.
Open Scope N_scope.
Local Opaque Yi evaluate.




Lemma YbBR {F}(s t:state 64 F)ev rec:
Ycp s ev rec ->
(forall a,YdW s ev a ->memory t a=memory s a) ->
forall b len,YcJ t ev b len ->YcJ s ev b len.
Proof.
intros Pk Keep b len[Del|(l & cap & Slot & Data & Size & Rest)].
- left;exact(Ya8f s t ev rec b len Pk Keep Del).
- destruct Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
right;exists l,cap.
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data(conj Size Rest))).
Qed.

Lemma YdEY {F}(s t:state 64 F)ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo:
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->YD t ev ->(forall b len,YcJ t ev b len ->YcJ s ev b len) ->
(forall l data cap,Yj t ev 88=panSem.Word l ->Yj t l 0=panSem.Word data ->Yj t l 16=panSem.Word(n2w cap) ->
Yj s ev 88=panSem.Word l /\Yj s l 0=panSem.Word data /\Yj s l 16=panSem.Word(n2w cap)) ->
table_heap_frame s t hp stop ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
((exists ws item,YaA s ws item) \/ hp=stop) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((Res & Pack) & Clear & Capacity)E Et Back Log Frame Keys W Earlier Before After.
assert(Id:forall e,YD t e ->e=ev).
{ intros e A;unfold YD in A,Et;rewrite Et in A;now injection A. }
pose proof Frame as[Ptr Top Al Span Bs Ts Dom Byte Words].
split;[split|split].
4:{ intros e Ae l data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct(Log l data 1 Slot Data Tiny)as(S0 & D0 & Tiny0);exact(Capacity ev E l data S0 D0 Tiny0). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct(Log l data cap Slot Data Size)as(Slot0 & Data0 & Size0).
destruct(Res ev E l data cap Slot0 Data0 Size0 Small Heap)as(H & owns & Rt & O).
split;[exact H|exists owns;split;[|exact O]].
exact(YEO s t bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Byte Words).
- intros e A;rewrite(Id e A).
refine(YdKA bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp stop
(Pack ev E)Frame _ _ _ Before After _);try(apply Keys;cbn;tauto).
intros b len U;left;exact(Back b len U).
- intros e A(w & q & b & len & c & k & Cache & Alloc & Seg & Rest);rewrite(Id e A)in Alloc.
destruct Earlier as[(ws & item & C)|EqHp].
2:{ subst stop;apply(Clear ev E);exists w,q,b,len,c,k;split;[|exact(conj(Back b len Alloc)(conj Seg Rest))].
destruct Cache as(h & H & Aligned & Cap & Low & Ready).
unfold Yo in Top,H;rewrite Top in H;injection H as <-.
exists hp;refine(conj Ptr(conj Aligned(conj Cap(conj Low _)))).
refine(Yh4 t s hp hp w q Ready(N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Byte)_).
intros base bytes a Region Fit;symmetry;apply Words.
pose proof(Ykw t hp w q Low Ready base bytes Region);unfold YA in Fit;lia. }
assert(Ct:YaA t ws item).
{ destruct C as(h & H & _ & _ & Low & Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yh4 s t hp stop ws item Ready(proj1 Span)W Dom Byte _).
intros base bytes a Region Fit;apply Words.
pose proof(Ykw s hp ws item Low Ready base bytes Region);unfold YA in Fit;lia. }
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj C(conj(Back b len Alloc)(conj Seg Rest))).
Qed.

Lemma Yjxw {F}(s t:state 64 F)ev rec hp stop bs pl rows n bo arr tx log buf address msg fence first lo:
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->YD t ev ->Ycp s ev rec ->
(forall a,YdW s ev a ->memory t a=memory s a) ->
table_heap_frame s t hp stop ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(exists ws item,YaA s ws item) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Head E Et Pk Keep Frame Keys W Earlier Before After.
refine(YdEY s t ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo Head E Et
(YbBR s t ev rec Pk Keep)_ Frame Keys W(or_introl Earlier)Before After).
intros l data cap Slot Data Size.
destruct Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
Qed.
End QbGK.

Module QbDe.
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

Import QK1 Qd6 QOF Qgb QeL QY QT Qa2 QU Qel QfF Qb8 QsG QZ QbF QjE Qf7 QoK QAC Qjg QaV Qbr QQ QbS Qer QdS QqM Qt3 Q06 QaS Qni QjA Qjt Qaq QdO QBl Qk5 QFV QhH Qad Qae.
Open Scope N_scope.

 
Definition logFields {F}(Q:state 64 F)(x:state 64 F)(ev:word 64):=
Yj x ev 112=Yj Q ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory x a=memory Q a) /\
forall l data cap,Yj x ev 88=panSem.Word l ->Yj x l 0=panSem.Word data ->
Yj x l 16=panSem.Word(n2w cap) ->
Yj Q ev 88=panSem.Word l /\Yj Q l 0=panSem.Word data /\
Yj Q l 16=panSem.Word(n2w cap).

Lemma logFields_refl {F}(s:state 64 F)ev:logFields s s ev.
Proof. split;[reflexivity|split;[intros;reflexivity|intros;auto]]. Qed.

Theorem packet_state_preciseLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YdW s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yef s p b len ->forall a,YA b len a ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->
logFields Q s ev ->YtC t ev rec tail /\logFields Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Ptr(Slot0 & Upper & Sq);split;[exact(YQP s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
split;[exact(eq_trans Ptr Slot0)|split;[intros a A;exact(eq_trans(High a A)(Upper a A))|]].
intros l data cap Slot Data Size;apply Sq;unfold Yj in Slot,Data,Size.
all:pose proof(proj1 Ps)as(tab & keys & nodes & ord & max & size & stride & Name & _);
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
- exact Slot.
- rewrite Own in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]);exact Data.
- rewrite Own in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]);exact Size.
Qed.

Theorem swap_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail i j sp hp rv:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->mapped s ->
Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yaw s ev rec ->
(forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->YtC t ev rec tail /\logFields Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev & R & Empty & Placed) & Bank & Record)Place Run.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(YaEC s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaG in *;rewrite G;exact A.
- intros a A;apply Keep;unfold Ylg.
destruct(YP4 s ev rec b(w2n c)hp(Yev s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ylg;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ylg.
destruct(YF1 s p r b0 len a(Yev s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
- unfold Yj;apply Keep;unfold Ylg.
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem stack_phrase_packetLog {F}(Q:state 64 F)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->
YZn s ev rec ->Yj s ev 88=panSem.Word l ->YBC s ev rec l ->
evaluate(stmt,s)=(r,t) ->YaU r ->logFields Q s ev ->YtC t ev rec tail /\logFields Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
pose proof Live as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Ysx stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->Ytw s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,Yls ev rec a ->Ytw s ev a ->memory t a=memory s a)
by(intros a K A;exact(YatQ stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yls ev rec a).
{ intros a[X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YOW YaOk Yie Ylu];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YP4 s ev rec base(w2n cap)hp(Yev s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YaL4 s ev rec hp a(Yev s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YF1 s p q b len a(Yev s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
- unfold Yj;apply KeepC;[split|apply Ba;right;rewrite Off by lia;lia].
+ right;rewrite Off by lia;lia.
+ intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
Qed.

Theorem exception_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp err rv:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->Yo s hp ->mapped s ->
Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->YtC t ev rec tail /\logFields Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
destruct(Ynl s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys & Keep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Yen ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(YaMR s ev rec hp a(Yev s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YF1 s p q b len a(Yev s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n Yy)with scratchStart in Hb;lia.
- unfold Yj;apply Keep;split.
+ intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
+ intro E;apply(f_equal(@w2n 64))in E;rewrite R32,Off in E by lia;lia.
Qed.
End QbDe.

Module QbJ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QK1 Qd6 QbDe QeL QY QT Qah QU QZY QZL QeO Qjf Qfq Qb8 QMD QBL QajV QeJ QaK QZ Qap Qf7 QHm QHg QlM QE6 QR8 QGN QXb QaV Qa0 Qbr QQ QbS Qbc Qbp Qer QdS Qt3 Qjz QaH QIS Qag QaS Qj6 QjA QN Qaq Qay QajH QMF QFV Qae.
Open Scope N_scope.

Definition xinvLog {F}(Q:state 64 F)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x /\logFields Q x ev.

Lemma logFields_mem {F}(Q:state 64 F)(x y:state 64 F)ev:memory y=memory x ->logFields Q x ev ->logFields Q y ev.
Proof.
unfold logFields,Yj;intros Mem;now rewrite Mem.
Qed.

Lemma xinvLog_data {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinvLog Q ev rec tail l x ->xinvLog Q ev rec tail l y.
Proof. intros N D A(X & S);exact(conj(Yhz x y root stack ev rec tail l N D A X)(logFields_mem Q x y ev(f_equal fst D)S)). Qed.

 
Lemma logFields_scratch {F}(Q:state 64 F)(s t:state 64 F)ev rec:
Ycp s ev rec ->YG ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->logFields Q s ev ->logFields Q t ev.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & T & _ & _ &
(l & data & count & max & Name & _ & Low & Top & _) & _)Fr Keep(Ptr & Upper & Sq).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split.
- unfold Yj;rewrite Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Ptr.
- split;[intros a A;rewrite Keep by lia;exact(Upper a A)|].
intros header d c Slot Data Size;unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj in Name;rewrite Name in Slot;injection Slot as <-.
rewrite Keep in Data,Size by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Sq l d c Name Data Size).
Qed.

Lemma xinv_phraseLog {F}(Q:state 64 F)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:
nested_frames root stack((ev,rec)::tail) ->Yd9(effect_function YcE fuel)stmt=true ->mapped x ->
xinvLog Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaU rr ->xinvLog Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx & Sq)E Good;split;[exact(YbBs stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx & Px & Plx & L88).
destruct(YPz x ev rec tail Px)as(hp & Hp).
exact(proj2(stack_phrase_packetLog Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtLog {F}(Q:state 64 F)(z t:state 64 F)root stack ev rec tail l exn:
mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yve,z)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Mz N(Lz & Sq)Er Handler;split;[exact(YbS2 z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(Yg9 z t exn(proj1 Mz)Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as(Sz & Pz & _ & _).
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
pose proof(Ycz z ev rec Sz)as Rlow.
destruct(YPz z ev rec tail Pz)as(hpz & Hpz).
destruct(exception_keeps_packetLog Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_ & Su).
exact(logFields_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvLog Q ev rec tail l s ->evaluate(YOc,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live & Sq)Run Good.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(Ycz s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:Yaw u ev rec).
{ apply(Ya30 s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->Yef s p b len ->forall a,YA b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YAO s p q)by(destruct In as[E|In];[injection E as <- <-;exact(Yev s ev rec Act)|exact(Yev s p q(Tl p q In))]).
destruct(YF1 s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(YcuL s u root stack ev rec tail hp N Ps Hp(Yzc s u M Mu)).
+ intros low L;unfold YaG in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaU r)by(destruct r;exact Good ||exact Logic.I).
assert(Squ:logFields Q u ev)by exact(logFields_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseLog Q YPi u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvLog_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply Yzc;[exact(YP _ _ _ _ Tail Mu)|exact(YP _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvLog Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixLog Q u t root stack ev rec tail l hp nbytes r(YP _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(xinv_immediate_bodyLog Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvLog_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply Yzc;[exact(YP _ _ _ _ Body M)|exact(YP _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:
95<=b<=127 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchLog Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z).
{ intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phraseLog Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem swap_dispatch_packetLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvLog Q ev rec tail l x).
change(P t).
refine(YdbW ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvLog_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx & _) & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx & Px & Plx & Lx) & Sq)E.
destruct(YPz x ev rec tail Px)as(hp & Hp).
destruct(YbzV x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(YaEC x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ylg;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py & Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+ unfold Yj in *;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l b:
144<=b<=159 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetLog Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsLog {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l i j sp rv:
nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->
Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l x ->
evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvLog Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0 & Sq)E;split;[exact(YdfM x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx & Px & Plx & Lx).
destruct(YPz x ev rec tail Px)as(hp & Hp).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvLog Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
xinvLog Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinvLog_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsLog Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Theorem extended_swap_packetLog {F}(Q:state 64 F)exchange(s t:state 64 F)root stack ev rec tail l:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(en:=YaY s(n2w(YJL exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;destruct(YaVl exchange)as(Route & Look).
apply(YcZj en z _ _ _(xinvLog Q ev rec tail l)r Route Look eq_refl M
(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinvLog Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(YctF ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|
refine(YctG ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvLog Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedLog Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YJL exchange))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

 
Theorem xinv_extended_bank_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:
Ypr b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packetLog Q false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packetLog Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetLog Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byteLog Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(xinv_static_byteLog Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QbJ6.

Module QcG8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QDb Qig QbGK QaIM Q1H QbGE Qpx QbJ6 QY Qah Qjf Qfq QeJ QaK Qa1 Qbj Qca Qc6 QaD QbE Qa5 QQ QbS Qbp Qab QaH QcO Qzr Qagj QjA QN Qay Qad.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Import Qdi Qak QaLQ Quw QaG Qbf QaO Qar Qaq QZ Qac.

Lemma Yils {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak x bs pl rows n bo arr tx log builder msg fence first ->
Yo x hp ->Ybut x y tx ->
exists a,w2n a+8<=w2n hp /\memory y a<>memory x a.
Proof.
intros(top & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & End & _)
Ptr(spec & old & r & stop & broken & Kind & Hp & Slot & ((Low & Width & Stride & Rep) & _) & _ & _ & _ & _ & _ & Damage).
unfold Yo in Ptr,H,Hp;rewrite Ptr in H,Hp;injection H as <-;injection Hp as <-.
destruct Damage as[Cell|(base & len & a & Seg & (Lo & Hi) & Diff)].
- exists(tx+n2w(record_offset spec))%w;split;[|exact Cell].
assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists a;split;[|exact Diff].
destruct(Ycu x hp _ _ _ _ Rep Low Stride base len Seg)as(_ & _ & Bound);lia.
Qed.

Definition YfgK {F}(x y:state 64 F):Prop:=
exists j,source_work YI YU x=Some j /\
(YbM x y j \/exists pc(op:word 8),
eval x(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 x)pc)Yan=Some(ValWord(w2w op)) /\
~Yer(Ybj(Ya2 x)pc)op).

Lemma Yilt {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf address lo:
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YU,s)=(None,t) ->Ybut s t tx ->YfgK s t.
Proof.
intros M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & _)R Run Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaQ YI YU s)as(j & W).
exists j;split;[exact W|].
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(pc & u & op & k & Pc & Fetch & Call & Grade & End & Cost)];[now left|].
right;exists pc,op;refine(conj Pc(conj Fetch _));intro Priced.
pose proof R as(hp & _ & _ & _ & H & _ & Max & _).
destruct(Yils s t _ _ _ _ _ _ _ _ _ _ _ _ hp R H Bad)as(a & Limit & Diff).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec(proj1 Xs))as Low.
destruct(YEK(Ybj(Ya2 s)pc)u ev rec hp op
Priced Fetch M Fr Low Gap(proj1(proj1 Xs))H Max Call)as(_ & _ & Keep).
apply Diff;rewrite(f_equal memory End:memory t=memory u);exact(Keep a Limit).
Qed.
End QcG8.

Module QctK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLW QY Qjf Qb8 QaK QZ Qap QaE QQ Qbp QcO QN Q8x Qkf.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.



Lemma Ye7S {F}(en out:state 64 F)ev rec(op:word 8):
(YtJ en op \/Ytl en op) ->
eval en Yan=Some(ValWord(w2w op)) ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->Yaw en ev rec ->
evaluate(Yz,en)=(None,out) ->
YD out ev /\Yj out ev 112=Yj en ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
Proof.
intros Short Fetch M Fe Gap Sx Call.
destruct(YaKY en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(_ & Cells).
assert(Bank:Ydo en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(YaqZ en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YD in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(YatK en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[exact(proj1(proj1 Wo))|split].
- unfold Yj;apply Cells;split.
+ intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+ rewrite Off by lia;lia.
+ intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
+ intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros a High;apply Obs;split;[right;exact High|].
intro E;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QctK.

Module QaWa.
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
Import QK1 Qata QGu QjJ QL4 Qel Qfq QeJ QaK QZ Qf7 Qnz QQ QbS Qbp QqM Qt3 Qjz QJ QeX QjA QN Qaq QG Qk5 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.

Lemma Yaj9(op:word 8):YjQ op ->
YaGN(w2w op)=true /\YYo(w2w op)=true.
Proof.
unfold w2w;intros[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;split;reflexivity.
Qed.

Theorem Yfq6 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->YaGN op=true ->YYo op=true ->
eval a Yan=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->forall x,YdW a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
destruct(Y3B input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
rewrite Bs in B;injection B as <-.
change(w2n Yy)with scratchStart in Hi.

pose proof Ps as(Act & Tl & _).
destruct(Yauz input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n ws+640<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X].
+ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:Yls ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(Ybbs input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End QaWa.

Module QciL.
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
Import Qata QaWa QaLQ QjJ Qa4l QY QNj Qel Qfq QeJ QaK QZ QaE Qnz QbS Qbp QJ Qbf QaG QN QG Qk5 QaO Qad Qeu QaT Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YbDv(s t:S) (ev bs:word 64):Prop:=
YD t ev /\
(forall hp,Yo s hp ->w2n hp<=w2n Yy ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall a,a=(ev+n2w 112)%w \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma YeaZ input ctxt s0 k(s t:S)root stack ev rec tail l(op:word 8)bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->YjQ op ->
eval s Yan=Some(ValWord(w2w op)) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->
YbDv s t ev bs.
Proof.
intros D start Site Read Fetch Bs Low N Live Call.
destruct(Yaj9 op Read)as(Check & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(proj1 Live)as Sx.
pose proof(Ycz s ev rec Sx)as Rec.
destruct(Y3B input ctxt s0 k s D Site)as(bsg & ws & Bsg & W & Fit).
rewrite Bs in Bsg;injection Bsg as <-.
destruct(Yauz input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fe Rec Gap(proj1 Sx)W Call)as((New & _) & _ & Keep).
split;[exact New|split;[intros hp _ Max a Lo Hi;change(w2n Yy)with scratchStart in Max;apply Keep;lia|]].
intros x At.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Ybbs input ctxt s0 k s t ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj _ eq_refl))Call).
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia.
Qed.

Lemma YhTk(s t:S)ev bs tx:
w2n bs<=w2n tx ->YbDv s t ev bs ->YbDv s t ev tx.
Proof.
intros Le(Act & Low & High);split;[exact Act|split;[|exact High]].
intros h H Max a L U;exact(Low h H Max a(N.le_trans _ _ _ Le L)U).
Qed.

Lemma Yjmv(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YD s ev ->YbDv s t ev tx ->
(Yu1 s msg bs ->Yu1 t msg bs) /\~Ybut s t tx.
Proof.
intros(top & _ & _ & _ & H & _ & Max & BT & Tx & Fence & Msg & End & _)Order Ev(New & Low & High).
specialize(Low top H Max).
split.
- intros Located child Act.
unfold YD in Act,New;rewrite New in Act;injection Act as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;unfold Yj;rewrite High by now left.
refine(conj Slot(conj _(conj Key Place))).
destruct Place as[->|Above];[rewrite Low by(rewrite Yq by(pose proof(w2n_lt top);lia);lia)|rewrite High by now right];exact Field.
- intros(spec & hp & r & stop & broken & Kind & Hp & Slot & (Ready & _) & _ & _ & _ & _ & _ & Damage).
unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
destruct Damage as[Cell|(base & len & a & Seg & (Lo & Hi) & Diff)].
+ assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+ assert(Mem:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Order spec _ Mem Slot)as Floor.
pose proof(Ytj s top r base len Ready Seg)as Bound.
destruct Ready as(Base & _ & Stride & Rep).
destruct(Ycu s top _ _ _ _ Rep Base Stride base len Seg)as(_ & _ & Upper).
apply Diff;apply Low;lia.
Qed.
End QciL.

Module QcG9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQB QciL QbJV QbjJ Q1l Qel QeJ QaK QZ Qaj QhE QQ QbS Qbp QJ QeX QN QG Qk5 Qahp Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeHi input ctxt s0 k(s t:S)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->(op=64 \/op=92) ->
eval s Yan=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yakv s bs tx msg fence first ->
evaluate(Yz,s)=(None,t) ->YbDv s t ev tx.
Proof.
intros D start Site Test Fetch M N Live Chain Prefix Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 Live)as Sx.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(lookup_effects input ctxt s0 k s t ev rec op bs tx msg fence first D Site Test Fetch M Fe Gap Sx Prefix Call)
as((Ok1 & Ok2) & _ & _ & Low).
split.
- destruct Test as[->| ->].
+ pose proof(YeaA input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
+ pose proof(Yfer input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
- split;[intros hp Ptr _ a L U;apply(Low hp Ptr);[lia|exact U|right;lia]|].
pose proof Prefix as(P & (h & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & _) & _).
change(w2n Yy)with scratchStart in Hi.
intros x At.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
destruct Test as[->| ->].
+ exact(YaTf start s t ev rec x bs(n2w 64)M0 Site ancestor_byte_checked Fetch Fe Gap Cls Hd Bs ltac:(lia)ltac:(right;lia)Cell Call).
+ exact(YbAc input ctxt s0 k s t ev rec x D Site Fetch M Fe Gap Cls Hd ltac:(lia)Cell Call).
Qed.
End QcG9.

Module Qcaq.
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
Import Qig Qakg QbGK Q1H Qvg Q1l QL4 Qah Qel Qfq QeJ QaK QZ Qf7 QaE QaD QhE QQ QbS Qbp QdS QjM Qt3 QN Qk5 Qad QqM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.

Definition Yc0M {F}(a out:state 64 F)ev rec:=
forall x,Yls ev rec x ->Yen ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory out x=memory a x.

Lemma YdKt {F}(a out:state 64 F)root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yo a hp ->Yc0M a out ev rec ->
(forall x,YdW a ev x ->w2n x+8<=w2n hp ->memory out x=memory a x) ->
forall x,YdW a ev x ->memory out x=memory a x.
Proof.
intros N Live Hp Cells Wint.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X];[exact(Wint x A X)|].
pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Cells x Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
Qed.

Lemma Yjxq {F}(start a out:state 64 F)root stack ev rec tail l op
bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
eval a Yan=Some(ValWord op) ->evaluate(Yz,a)=(None,out) ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj a bs pl rows n bo arr tx log buf address msg fence first lo ->
YQk op=true ->YD out ev ->
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall x,w2n x+8<=scratchStart ->memory out x=memory a x) ->
Yc0M a out ev rec ->
Yfj out bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After M N Live Fetch Call(ws & item & L & _ & _ & _ & _ & (Cache & _) & _)Head Check Active Keys Wint Cells.
pose proof Cache as(hp & Hp & Al & Hi & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(Yjxw a out ev rec hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head
(proj1(proj1 Sx))Active Act _ _(YQp a out _ M Fetch Check Call)
(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call)
(ex_intro _ ws(ex_intro _ item Cache))Before After).
2:{ constructor;[exact Hp|unfold Yo;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|intros x I;apply Wint;lia]. }
apply(YdKt a out root stack ev rec tail l hp N Live Hp Cells).
intros x _ Bound;apply Wint;lia.
Qed.
End Qcaq.

Module QcHa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qakg Qcaq Qj2 Qcin QcY1 Qon Qb8 QaK Qap QbQ Qrs QTW QQ Qru Qbp QjI QJ QN QG QmK QoT Qaw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Import ListNotations.

Lemma YeGX input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yz s ->Yl4 s v ->
~(v=81 \/exists rev,v=YJ0 rev) ->QTW.Y1h s ->
mapped s ->Y7 s ->Yaw s ev rec ->Yab s ev ->
eval s Yan=Some(ValWord(n2w v)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(Yz,s)=(None,t) ->
YQk(n2w v)=true /\Yc0M s t ev rec.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
split.
{ destruct Kind as[->|[(Copy & _)|[Eq|[Rev|(Store & _)]]]].
- apply YejD;clear;cbn;tauto.
- apply YejD;clear - Copy;cbn;intuition congruence.
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct Store as[->| ->];[exact(Yfbv true)|exact(Yfbv false)]. }
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
intros x Cls Out Rx N32 N40 _ Cp.
destruct Kind as[->|Kind].
- exact(Ycqt input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy & Ready)|Kind].
+ destruct(Yub s ev Buf A(Ready ev E))as(Lc & Gc & GM & Al & Roof).
destruct Copy as[->|[->|[->| ->]]].
* exact(Ybc1 input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(Ybc1 input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(Ycxj input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
* exact(Ycsq input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+ destruct Kind as[Eq|[Rev|(Store & Check)]].
* exfalso;apply Other;now left.
* exfalso;apply Other;now right.
* destruct(YaTS s ev rec Fr St Buf(Check ev E))as(cur & gas & Lc & Gc & GM & Al & Roof).
destruct Store as[->| ->].
-- exact(YcFv s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(Ychc s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End QcHa.

Module QcHb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QciL Qcaq QcHa Qj2 Qau Qel Qfq Qb8 Qan QaK QZ Qap QbQ Qaj Qqd QQ QoI Qbp QdS QjM QjI QJ QN QG Qk5 Qad Qaw Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeIU input ctxt s0 k(s t:S)ev rec(op:word 8) (bs hp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->Yl4 s(w2n op) ->
eval s Yan=Some(ValWord(w2w op)) ->
Yo s hp ->w2n hp<=w2n Yy ->w2n YF<=w2n bs ->mapped s ->Y7 s ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
YbDv s t ev bs.
Proof.
intros D start Site Read Fetch Ptr Max Low M Arena Buf Fe Gap Sx Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YQB start s M0(Yad guestAst _ s0 D)Site)as KR.
pose proof(Ycz s ev rec Sx)as Rec.
assert(Cells:Yc0M s t ev rec).
{ destruct(classic(w2n op=81 \/exists rev,w2n op=YJ0 rev))as[Basic|Other].
2:{ exact(proj2(YeGX input ctxt s0 k s t(w2n op)ev rec D Site Read Other KR M Arena Sx Buf Fetch Fe Rec Gap Call)). }
change(eval s Yan=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Basic as[Eq|(rev & Eq)];rewrite Eq in Fetch.
- intros a Cls Hd Ra N32 N40 _ Cell.
exact(Yb3V s t ev rec a Fetch M Fe Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- intros a Cls Hd Ra N32 N40 Out Cell.
exact(Yb5i input ctxt s0 k s t rev ev rec a D Site Fetch M Fe Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call). }
destruct(Yadz input ctxt s0 k s t(w2n op)ev rec hp D Site Read KR M Arena Sx Buf Fetch Fe Rec Gap Ptr Max Call)as(St1 & _ & Mem).
split;[exact(proj1 St1)|split].
- intros h H _ a L U;unfold Yo in H;rewrite Ptr in H;injection H as <-;apply Mem;lia.
- intros x At.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Cells x Cls Hd ltac:(lia) (Ne 32 ltac:(lia)ltac:(lia)) (Ne 40 ltac:(lia)ltac:(lia))_(conj Sx(conj _ eq_refl))).
+ intros i I;unfold Ylg;cbn[YO9 List.In]in I;lia.
+ intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia.
Qed.
End QcHb.

Module Qdup.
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
Import BBCopy Qatc Qavd Qbt5 QGm QY QeJ QcK QaK QZ QaE QbQ QdL QQ QbS Qbp QJ Qac QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yjxi(start s u t:S)root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached QG.entry_call start Yz s ->
160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yab s ev ->Y7 s ->YdU s ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yjs s bs tx msg fence first ev ->
evaluate(Yz,s)=(None,u) ->Yl t=Yl u ->
YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) /\
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End.
pose proof X as(((Ev & _) & _) & (Act & _) & _ & L).
pose proof(Ycy3 s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L Res Lay)as Storage.
destruct(Yub s ev Buf Arena(Copy ev Ev))as(H32 & H64 & Gas & Align & _).
destruct(Y3N start s u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms Nest X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as((New & _) & _ & _ & Keep & Slots & _).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)End).
split;[change(YD(Yl t)ev);rewrite End;exact New|].
split;[unfold Yj;rewrite Mem;exact(Slots 112(or_introl eq_refl))|].
split;[|rewrite Mem;exact Keep].
intros a Above;rewrite Mem.
destruct(YarU start s u root stack ev rec tail l op _ _
M Site Range Fetch Ms Nest X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as((_ & High) & _).
apply High;split;[now right|].
destruct(YaJ _ _ _ Nest)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qdup.

Module Qduq.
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
Import BBCopy Qdup QaLQ QGm Qa4l QY QeJ QaK QZ QaE QbQ QQ QbS Qbp QJ Qac QbW QaG QN Qaq QG QaO Qbm QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yjw5(start s u t:S)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached QG.entry_call start Yz s ->
160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yab s ev ->Y7 s ->YdU s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yjs s bs tx msg fence first ev ->
evaluate(Yz,s)=(None,u) ->Yl t=Yl u ->
(Yu1 s msg bs ->Yu1 t msg bs) /\~Ybut s t tx.
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy(hp & old & fresh & warm & Lay)Res Call End.
pose proof(proj1(proj1(proj1 X)))as Ev.
destruct(Yjxi start s u t root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first
M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End)as(New & Slots & High & Keep).
destruct Lay as(Ptr & _ & _ & _ & Fit & FM & Top & Bound & _ & _ & _ & Tx & _ & Group & _).
split.
- intros Located child Active.
unfold YD in Active,New;rewrite New in Active;injection Active as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans Slots Slot)(conj _(conj Key Place))).
unfold Yj;destruct Place as[->|Above].
+ rewrite Keep;[exact Field|right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ rewrite High by exact Above;exact Field.
- intros(spec & h & r & stop & broken & Kind & H & Slot & (Ready & _) & _ & _ & _ & _ & _ & Damage).
destruct Damage as[Cell|(base & len & a & Seg & W & Diff)].
+ assert(Small:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yj;apply Keep;right;left;unfold YA.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & row & post & Eq & Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Field;rewrite Slot in Field;injection Field as Same.
pose proof(Ya6 s h hp r row Ready(proj1(proj1 Group row InRow))Same)as Id;subst row.
apply Diff;apply Keep;right;right;right;exists r,base,len;auto.
Qed.
End Qduq.

Module QcHc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QctJ QcG8 QctK Qor QJ QG Qdi Qak Qpx QbDe QbJ6 Qa4l QY Qjf Qfq QZ Qa1 Qca QaE QQ QbS Qbp QaH QcO Qzr Qac QaG QN Qay.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qsl QbjJ QcG9 Qho QcHb Qj2 QbQ Qaw Qan Qae QaK QjJ QciL QaLQ Qeu.

Import Qduq Quj Qug BBCopy Qaj QJz QeE.

Definition YdSm(s t:S):Prop:=
exists j,source_work YI YU s=Some j /\
(YbM s t j \/ ~YbM s t j /\exists pc(op:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) /\
~Yer(Ybj(Ya2 s)pc)op /\
List.In(w2n op)Yfi /\ ~ (160<=w2n op<=164)).

Lemma Yh2e input ctxt s0 k(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU s ->
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->w2n YF<=w2n bs ->Y7 s ->
YdU s ->log_ready s bs tx msg fence first ->
(forall v,~YaXI s v) ->
(forall e,YD s e ->Yab s e) ->
evaluate(YU,s)=(None,t) ->
((Yu1 s msg bs /\~Yu1 t msg bs) \/Ybut s t tx) ->
YfgK s t ->YdSm s t.
Proof.
intros D start Site M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & Prefix & _)
R Order Sponge Arena Copy Logs Ranges Buf Run Bad(j & W & Cases).
exists j;split;[exact W|].
destruct(classic(YbM s t j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
destruct Cases as[Done|(pc & op & Pc & Fetch & Other)];[contradiction|].
exists pc,op;refine(conj Pc(conj Fetch(conj Other _))).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2 s)pc)in *.
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & BT & Tx & Fence & Msg & Bound & Bs & _).
change(w2n Yy)with scratchStart in Max.
pose proof(YlC _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
assert(NotLog:~(160<=w2n op<=164)).
{ intro Range.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yjw5 start en u t root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log builder msg fence first
M0 Dispatch Range Fetch M Nest Xs(Buf ev Ev)Arena Copy(Yz3 s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl R)
(Ysf s en bs tx msg fence first ev eq_refl(Logs ev Ev))Call End)as(Target & Marks).
destruct Bad as[(Before & After)|Damage];[exact(After(Target Before))|apply Marks].
destruct Damage as(spec & h & r & stop & broken & Kind0 & H & Slot & Tr & Rest).
exists spec,h,r,stop,broken;refine(conj Kind0(conj H(conj Slot(conj _ Rest)))).
exact(Yed s en h r Tr eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
split;[|exact NotLog].
apply NNPP;intro Excluded.
assert(Kind:(w2n op=64 \/w2n op=92) \/YjQ op \/Yl4 s(w2n op)).
{ apply NNPP;intro No.
assert(Case:YGH(w2n op))by(exact(Yabd _ op(fun A=>No(or_intror(or_introl A)))
(fun B=>No(or_introl(or_introl B)))(fun T=>No(or_introl(or_intror T)))Other)).
destruct(YaCs s _(fun B=>No(or_intror(or_intror B)))Case)as[Writers|(_ & Fail)].
- exact(Excluded Writers).
- exact(Ranges _ Fail). }
assert(Fields:YbDv en u ev tx).
{ destruct Kind as[Lookup|Rest].
{ exact(YeHi input ctxt s0 k en u root stack ev rec tail l(w2n op)bs tx msg fence first
D Dispatch Lookup Fetch M Nest Xs(Yk0 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))
(owned_packet_frame s en _ _ _ _ _ eq_refl Prefix)Call). }
apply(YhTk en u ev bs tx ltac:(lia)).
destruct Rest as[Ar|Mem].
- exact(YeaZ input ctxt s0 k en u root stack ev rec tail l op bs D
Dispatch Ar Fetch Bs ltac:(lia)Nest Xs Call).
- destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
exact(YeIU input ctxt s0 k en u ev rec op bs hp D Dispatch Mem Fetch Ptr Max Sponge M Arena(Buf ev Ev)Fe Gap(proj1 Xs)Call). }
destruct Fields as(Active & Low & High).
assert(Keep:YbDv s t ev tx).
{ split;[change(YD(Yl t)ev);rewrite End;exact Active|].
split.
- intros h H MaxH a L U;rewrite(f_equal memory End:memory t=memory u);exact(Low h H MaxH a L U).
- intros a A;rewrite(f_equal memory End:memory t=memory u);exact(High a A). }
destruct(Yjmv s t ev bs pl rows n bo arr tx log builder msg fence first R Order Ev Keep)as(Target & Marks).
destruct Bad as[(Before & After)|Damage];[exact(After(Target Before))|exact(Marks Damage)].
Qed.
End QcHc.

Module Qcar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qa1V QLW QaVi QT QU QeO Qel QVG Qan QaK Qaj QaV QhE Qp1 QdN QQ Qa6 QbS Qbp Qgf Qab Qai QaH QJ QaW Qac Qag QiU Qaa QN QEZ QG Qay Qk5 QhH.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.

Theorem YbTf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yls ev rec addr ->Yen ev rec addr ->YKO ev addr ->w2n rec<=w2n addr ->
cellP s ev rec addr(memory s addr) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=YaY s(n2w op)).
pose proof(Yis _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct YxT as(Cc & Ka & Kc).
exact(YaWV false input ctxt s0 k _ YjM YCA h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct YxT as(Cc & Ka & Kc).
exact(YaWV false input ctxt s0 k _ YjM QjY.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc & Ka & Kc).
exact(YaWV true input ctxt s0 k _ YBq size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main sys en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main sys en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qcar.

Module Qdur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY QVb Qcar QY QT Qfq Qan QaK QZ QaE QbQ Qaj QQ QbZ Qa6 QbS Qbp Qai QJ QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Lemma YhuP input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YdU s ->Yab s ev ->Y7 s ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main Kind Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Live as(N & J & ((Ev & Cur & Empty & St) & L) & Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(Ycz s ev rec Sx)as Rec.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(Yub s ev Buf Arena(Copy ev Ev))as(H32 & _ & _ & Align & _).
assert(Price:exists code,YP0 code=(n2w op:word 64)).
{ destruct Kind as[->|[->| ->]];[exists ReadBalance|exists ReadHash|exists ReadSize];reflexivity. }
destruct Price as(code & Id).
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(Ydgd code input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P ltac:(now rewrite Id)Call Low(ex_intro _ _(conj H32 Align)))as(((New & _) & Obs) & _).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yq in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yj.
refine(YbTf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _
D Kind Sys Site U P Time Floor Order N Rec J Ix L _ _ _ _(conj Sx(conj _ eq_refl))Fetch Call).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- destruct St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & _).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;rewrite Off by lia;lia.
Qed.
End Qdur.

Module QcZ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy Qdur Qpx Qa4l QY QT Qan QaK Qdi Qa1 Qca Qak QaE QbQ QuH Qpb QQ Qbp Qai QaH Qsl Qor QJ Qac Qaa QN QG Qay Qaw.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Definition Ye2R(s t:S)msg:Prop:=
forall j pc(op:word 8),source_work YI YU s=Some j ->
~YbM s t j ->eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) ->
w2n op=49 \/w2n op=63 \/w2n op=59 ->
(exists ev,YD s ev /\Yj s ev 112=panSem.Word msg /\
YD t ev /\Yj t ev 112=panSem.Word msg) /\
Yj t msg 32<>Yj s msg 32.

Lemma YhvC input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
Y7 s ->YdU s ->(forall e,YD s e ->Yab s e) ->
evaluate(YU,s)=(None,t) ->
Yu1 s msg bs ->~Yu1 t msg bs ->Ye2R s t msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Arena Copy Buf Run Located Bad j pc op W Non Pc Fetch Kind.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2 s)pc)in *.
pose proof(YlC _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YoT bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(YD s child)in E';unfold YD in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D(Yn _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
destruct(YhuP input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order
(conj Nest(conj(conj Xs(conj(Yk0 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))(conj(conj(proj1 Live)L)Ix)))
Copy(Buf ev Ev)Arena Fetch Call)as(New & Ptr & High).
assert(Et:YD t ev)by(change(YD(Yl t)ev);rewrite End;exact New).
assert(Keep:Yj t ev 112=Yj s ev 112)by(unfold Yj;rewrite(f_equal memory End:memory t=memory u);exact Ptr).
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
assert(Diff:Yj t pm 32<>Yj s pm 32).
{ intro Same;apply Bad;intros child Act.
unfold YD in Act,Et;rewrite Et in Act;injection Act as <-.
exists pm,addr;exact(conj(eq_trans Keep Slot)(conj(eq_trans Same Field)(conj Key Place))). }
destruct Place as[->|Above].
- split;[exists ev;rewrite Keep;auto|exact Diff].
- exfalso;apply Diff;unfold Yj;rewrite(f_equal memory End:memory t=memory u);exact(High _ Above).
Qed.
End QcZ0.

Module QcZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QGw QcHc QaLQ Qpx QctI QcZ0 QT Qan QaK Qdi Qa1 Qca Qak QaE QuH Qpb QQ Qbp Qai QaH Qsl Qor QJ Qaa QN QG Qay.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition Ydgl(s t:S):Prop:=
exists j pc(op:word 8),source_work YI YU s=Some j /\
~YbM s t j /\eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) /\
(w2n op=49 \/w2n op=63 \/w2n op=59).

Definition Ygwl(s t:S):Prop:=YdSm s t /\~Ydgl s t.




Lemma YjWM(s t:S)tx msg:
YdSm s t ->Ye2R s t msg ->
(Ydgl s t ->Yfe s t tx msg) ->Ygwl s t.
Proof.
intros Res Root Keep;split;[exact Res|intro Hit].
pose proof(proj1(Keep Hit))as Same.
destruct Hit as(j & pc & op & W & Non & Pc & Fetch & Kind).
exact(proj2(Root j pc op W Non Pc Fetch ltac:(tauto))Same).
Qed.

Lemma Yhva input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(YU,s)=(None,t) ->
Ydgl s t ->Yfe s t tx msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Run(j & pc & op & W & Non & Pc & Fetch & Kind).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2 s)pc)in *.
pose proof(YlC _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YoT bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(YD s child)in E';unfold YD in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D(Yn _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
pose proof(Yd7f input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order Nest Lo
(conj Xs(conj(Yk0 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))Ix L Fetch Call)as Effect.
exact(Ygn s en t tx msg(Ygl s en tx msg eq_refl)
(Ygn en u t tx msg(proj2 Effect) (Ygl u t tx msg End))).
Qed.
End QcZ1.

Module QcHd.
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
Import QaLU QbDc QT QU QeO Qel QaK Qap QaE QaV QhE QQ Qbp QaH QJ Qac Qag Qni QiU QN QEZ Qay QhH.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Ye79 {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yen ev rec addr ->
let Q:=YFx bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Q y /\cellP y ev rec addr(memory a addr)) ->
evaluate(Yz,a)=(None,out) ->Q out /\YD out ev /\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x /\cellP x ev rec addr(memory a addr) ->Q y /\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I & St);split;[exact(YasY bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z /\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(I & ((E & _) & _) & _ & Same).
exact(conj(YasY bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz & ((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
destruct(Ynl entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv & Keep).
split.
2:{ split.
- unfold YD;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(YasY bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(Ycyi bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros loc Hi;apply Words;lia.
Qed.
End QcHd.

Module QcZ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd6 Q4u QeL QY QT QU Qm7 QZ Qap QaE QaV Qbr QQ Qbp Qer QJ Qac QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
 
Theorem Yg3X {F} root(start s t:state 64 F)ev msg target r
(P:state 64 F->Prop):
reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YG ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
(forall x,P x ->YD x ev) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall stmt x y o fuel,Yd9(effect_function YcE fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaU o ->P y) ->
(forall en z v,reached root start(Yh guestFn_get_account)en ->
Ya en(strlit "addr")target ->P en ->
evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytv,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase Ytv s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase Ytv s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YP _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(Y7h s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(Y7h s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHw]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHw])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(YazK mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHw](Yh guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YP _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yhw(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QcZ2.

Module Qdus.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaAl QaLU Qkh Qa1V QJ3 QbDc QcZ2 QY QT Qke Qan Qaj Qm4 Qnl Qhk QaV QhE Qp1 QdN Qeg QQ Qa6 QbS Qgf Qab Qai QJ QaW Qag Qaa QN QkW QG Qk5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yk6c input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
YcL bs target ->
Yls ev rec addr ->w2n rec<=w2n addr ->
let P:=fun s=>cellP s ev rec addr(memory h addr) /\
YFx bs pl rows n bo arr tx log builder msg fence first h s /\rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Cl High P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Yg3X body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cell & Rows & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cellP_data x y ev rec addr _(f_equal(@Yx _)F)Cell)|].
split;[exact(YasY bs pl rows n bo arr tx log builder msg fence first h x y F Rows)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cell & Rows & J & Ix & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YZZ stmt x y ev rec fuel o addr _ Check Mx Fr Gap Cl Cell Call Flow)|].
split;[exact(YbNA bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rows)|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cell & Rows & J & Ix & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:YdQ en bs tx target).
{ destruct TK as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
pose proof(proj2(Y4R input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key))as Keep.
split;[exact(YMg en z ev rec addr _ Fr Gap High Cell(proj1(proj1 Jz))Keep)|].
split.
{ refine(Y0d bs pl rows n bo arr tx log builder msg fence first h en z Rows _).
exact(YaSV input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor target Kp Kb Key(proj1 Rows)). }
split.
+ exact Jz.
+ exact(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End Qdus.

Module Qbrs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaLU Qaf6 QcHd Qdus QY QT Qel Qan QaK QZ QaE Qaj QhE Qp1 QdN QQ Qa6 QbS Qgf Qab Qai QJ Qag Qaa QN QG Qk5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Ycaw input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
Yxz s ev msg bs ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
YFx bs pl rows n bo arr tx log builder msg fence first s t /\YD t ev /\memory t x=memory s x.
Proof.
intros D start main body Sys At U V Time Floor Order N(cm & target & C & Target & TK & Place)Lo J Ix L Fetch Call x Where.
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Top & _ & _ & _ & Msg & Bound & _).
change(w2n hp<=scratchStart)in Top;lia. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof(proj1(proj1 J))as Sx.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
refine(Ye79 main sys s t ev rec 71 x bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Gap Lo Hd _ Call).
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(Yahk bs pl rows n bo arr tx log builder msg fence first h h(proj1 Lh)eq_refl)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(Chx:cellP h ev rec x(memory h x))by(rewrite Mem;exact(cellP_data s h ev rec x _(f_equal(@Yx _)Eq)Cell)).
destruct(Yk6c input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b x
D Sys Site U V Time Floor Order N Lim Ch Th TK Cls ltac:(lia)
(conj Chx(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))))Run Good)as(Cy & By & Jy & _).
rewrite Mem in Cy.
exact(conj(Y0d bs pl rows n bo arr tx log builder msg fence first s h y(Yahk bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)By)Cy).
Qed.
End Qbrs.

Module QbXZ.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.





 
Lemma YbVl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->(forall spec,call_mark spec ->record_offset sp<>record_offset spec) ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Yfe s t tx msg.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Sp Off Field M T Body.
destruct(Ybg _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YV item c k ->YS b len c k) ->
YA b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yat(fun x n=>x=b /\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(YjU s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(YeZ _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Yu7 s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold YA,YS in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(YbVm s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yv item<>Yv q).
{ rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))sp spec _ _ Sp Member(Off spec Kind)Sl(proj1 Binding)). }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma YboF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp next:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->w2n log+YH<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp next log ->
Yfe s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _)Post Hp After D B W.
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
refine(YbVm s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(proj2(proj1 Group q I)log YH b len Own Seg)as Apart.
unfold YA in Cell;unfold YS in Apart;apply W;lia.
Qed.
End QbXZ.

Module QaWZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qkh QcsR QTB Qas QY QT QX0 QU QJ7 Qqa Qp7 QZ QaD Qge Qj8 QQ Qgr Qab Qbn QJ Qac QbW Q81 Qbls QaJQ Qie Qim QazE QmP QaR QN Qaq Qar QG Qaz QaO Qad QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YUd {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns.
Proof.
intros Eq Rt.
apply(Yiz s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(Yl t)a=memory s a);now rewrite Eq.
Qed.

Lemma Ya0W {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns:
mapped s ->YZ s bs tx msg fence first owns ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
owns log YH ->
Yte s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->YPn s en hp top log ->
YZ en bs tx msg fence first owns /\Yo en top /\Yj en tx 64=Word tab /\exists r,Yv r=tab /\YaM en top r.
Proof.
intros M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(Yc7 s hp h H Ptr)as Eq;subst h.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YU5 s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YVi en hp top r);[|exact(proj1 Span)].
apply(Yed s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yil s hp r b len Tr Seg).
pose proof(Far log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia.
Qed.

Theorem YhjJ {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->YeG s t bs tx msg fence first.
Proof.
intros Ms(prior & (rn & N & _ & D & _ & R & O & _) & _)Before After Slot T K Cases extra Rt.
set(owns:=fun b len=>extra b len \/YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:YZ s bs tx msg fence first owns)by exact(Yp6 s bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(Own:owns log YH)by(right;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
assert(Buf:owns(YE bs)64)by(right;left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity).
destruct(Yd3n en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YE bs)value rv owns
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (Yddd en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(Pfin & _).
exact(YUd fin t bs tx msg fence first owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YU5 s t bs tx msg fence first hp hp owns log Pair H _ Al(conj(N.le_refl _)Lim)Before After Own _ _ Dom Byte _).
* unfold Yo;rewrite Glob;exact H.
* now rewrite Glob.
* now rewrite Glob.
* intros a _ _;now rewrite Mem.
+ destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
apply(YUd fin t bs tx msg fence first owns Ft).
refine(proj1(YbxN en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _)).
intros _ h q _((_ & Field) & _)Ready;change(Yj en tx 64=Word(Yv q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Ya6 en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End QaWZ.

Module Qdut.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QGw QciK QbXZ QaWZ Qas QY QT QU Qp7 QaD QQ Qab QJ QfY QaJQ Qie QaG QN QG Qaz QaO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YlCi {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yfe s t tx msg.
Proof.
intros Ms(prior & (rn & N & _ & D & _ & R & O & _) & _)Before After Slot T K Cases Post.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(Ygn s en t tx msg
(YboF s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(Ygn en fin t tx msg _(Ygl fin t tx msg Ft)).
refine(YbVl en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen(Ycd t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)
ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(YdlA s t tx msg Same Dom Byte).
+ destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(Ygn s en t tx msg
(YboF s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(Ygn en fin t tx msg _(Ygl fin t tx msg Ft)).
refine(YbVl en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen(Ycd t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)
ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End Qdut.

Module Qduu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGw QCE Qdut QbC5 Qas QU QGT Qt5 Qp7 Qij QaD QQ Qh7 Qaf Qao Qbwu QJ QfY QaG QN QG Qaz Qav Qaeo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem YhjU {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->Yfe u t tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Ygn u en _ tx msg(Ygl u en tx msg eq_refl)_).
refine(Ygn en z _ tx msg _(Ygl z(empty_locals(set_locals(locals u)z))tx msg eq_refl)).
refine(YlCi start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycd(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
right;exact(conj Visit Body).
Qed.
End Qduu.

Module Qduv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbL Qbe QaB QGw QaZ7 QCE QaGd Qa6V QaQ8 Qduu QdP Qas QT QU Qro Qdl Qqa Qp7 QlZ Qij QaD QQ Qa6 Qat Qab QDh Qh7 QJ QfY Qaa QaG QN Qa3 QG Qaz Qby QDy Qad Qae.
Import QxD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem YlCu {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->Yfe e t tx msg.
Proof.
intros builder P M0 At(Early & _)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDo e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YarJ e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-Yfe _ ?last _ _=>
pose proof(Ycd last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(Ygn e t2 last tx msg _(Ygl t2 last tx msg eq_refl))end.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(Ygn e x2 t2 tx msg Pair2 _).
exact(YhjU start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(stop:=Yaa h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(Yv0 x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with |-Yfe _ ?last _ _=>
pose proof(Ycd last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(Ygn e t4 last tx msg _(Ygl t4 last tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Ygn e x2 t4 tx msg Pair2 _).
refine(Ygn x2 x5 t4 tx msg _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(Y9V x2 x5 bs pl rows n bo arr tx log builder msg fence first h RM2 RM5 _(eq_trans D5 D4') (eq_trans B5 B4) (fun a _=>Keep a)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(YhjU start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qduv.

Module Qduw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qh9 Qd6 Qbe QaLU Qa1V QGw Qa9B Qxu QPb QaVh QbDc QCE Qaqw Qduv Qbww QaGx Qa9C QaWQ Qas QY QT Qa2 Qy3 Qp7 QZ Qap QFC Qij QaD QaV QhE Qnf QQ Qa6 QEi QeV Qab Qd7 Qh7 QJ Qag Qis QaS5 Qaa QN Qaq QtW Qa3 QG QBl Qk5 Qaz Qby Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YlDN {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab) ->
scratchStart<=w2n rec ->(Yls ev rec addr /\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
YFx bs pl rows n bo arr tx log builder msg fence first h t /\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\YFx bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ exact(Ybjy bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
pose proof(Yahk bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(Ycyi bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YBk _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ pose proof(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)
as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(proj1 PairX)as(top & _ & _ & _ & Ptr & _).
refine(Y0d bs pl rows n bo arr tx log builder msg fence first h x z PairX
(Ybjx bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YMg x z ev rec addr _ Fr Gap(proj2 Clear)Current
(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YMg x z ev rec addr _ Fr Gap(proj2 Clear)Current
(YIs x z ev rec Fr Gap(YaeK x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(Y0d bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(Ygn x en z tx msg(Ygl x en tx msg eq_refl)_).
exact(YlCu start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qduw.

Module QctL.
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
Import QaLU QcHd QCE Qduw Qas QY QT Qah QR6 Qel QsG QQH QFB QaDp QaBA Qy3 QEK Qp7 QaK QZ Qap QaE Qawa QuH QaD QacC QhE QQ Qbp Qab Qai Qcf Qaf Qc1 QJ Qag Qaa Q6C QN QG Qk5 QaO Qeu.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem Yd20 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
YbT s tx ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
(Yls ev rec addr /\w2n rec<=w2n addr) ->Yen ev rec addr ->cellP s ev rec addr(memory s addr) ->
YFx bs pl rows n bo arr tx log builder msg fence first s t /\YD t ev /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(Ye79 main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YlDN start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(Y0d bs pl rows n bo arr tx log builder msg fence first s h y
(Yahk bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.

Theorem YffP input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YZn s ev rec ->
YbT s tx ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
YFx bs pl rows n bo arr tx log builder msg fence first s t /\YD t ev /\memory t x=memory s x.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call x Where.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(Yd20 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End QctL.

Module QbwJ.
Import Qlj.
Import Qab QcO Qho.
Import QcG0 QGm Quj QauF.
Import Quw Qduc Qtj Qpa.
Import Qduf Qvg Q8y QlT QdZ QR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy QGw Qdui QcG7 QcHc QaLQ QcZ1 Qpx Qbrs QCE Qa4l QctL Qas QY QT Qau Qan Qp7 QaK Qdi Qa1 Qca Qak QaE QbQ Qaj QuH QaD Qpb Qp1 QQ QbS Qbp Qai QaH Qsl Qor QJ Qac Qaa QN QG Qay Qaz Qeu Qaw.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition Yabn(s:S)bs pl rows n bo arr tx log buf(address:word 64)msg fence first:Prop:=
exists head cell dir floor packet stop,
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s /\
w2n log<=w2n bo /\w2n bo+88<=w2n arr /\w2n log<=floor /\w2n tx+72<=w2n address.

Definition YeTW(s t:S):Prop:=
exists j pc(op:word 8),source_work YI YU s=Some j /\
~YbM s t j /\eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) /\
(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255).

Lemma Ykjp input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log msg fence first buf address lo items kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
Y7 s ->YdU s ->(forall e,YD s e ->Yab s e) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YbT s tx ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yabn s bs pl rows n bo arr tx log buf address msg fence first ->
Ybx s msg ->YfO s tx ->
(forall e,YD s e ->Yjs s bs tx msg fence first e) ->
evaluate(YU,s)=(None,t) ->
Yu1 s msg bs ->YeTW s t ->Yfe s t tx msg /\Yu1 t msg bs.
Proof.
intros D start main builder Sys Site U P Time Floor M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Arena Copy Buf KeyGap After Fields Rows SP Nib Kpl PL Kglobal Layout Context85 Warm Marks ResLog Run Located(j & pc & op & W & Non & Pc & Fetch & Kind).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2 s)pc)in *.
pose proof(YlC _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YoT bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(YD s child)in E';unfold YD in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D(Yn _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
change(eval en Yan=Some(ValWord(n2w(w2n op))))in Fetch.
assert(J:rj_inv en ev rec tail l bs tx msg fence first en).
{ exact(conj Xs(conj(Yk0 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))). }
assert(Both:Yfe en u tx msg /\YD u ev /\Yj u ev 112=Yj en ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory u x=memory en x)).
{ destruct Kind as[Kind|[Kind|[Kind|[Kind|[Kind|Kind]]]]];rewrite Kind in Fetch.
- pose proof(Ycaw input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Dispatch U P Time Floor Order Nest(Located ev Ev)Lo J Ix L Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_ & Records) & Act & Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- split.
+ exact(proj2(Yesf input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy(Buf ev Ev)Sys Dispatch U P Time Floor Order Nest Lo J Ix L Fetch Call)).
+ exact(Yiad input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D KeyGap After Sys Dispatch U P Time Floor Order(conj Nest(conj J(conj(conj(proj1 Live)L)Ix)))
Copy(Buf ev Ev)Arena Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(YcK s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(pose proof(proj1 Order);lia)After eq_refl Rows)as Ren.
pose proof(YffP input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M0(Qau.Yad guestAst _ s0 D)Sys Dispatch Cut U P After Fe Gap Lo(proj1 Xs)Fields Ren Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_ & Records) & Act & Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yub s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len & _ & _ & Mod & _).
exact(Ylea input ctxt s0 k lower sys en u bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb
D M0(Qau.Yad guestAst _ s0 D)Sys Dispatch Time U P SP Nib Kpl PL Fr Sep
(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev)Fields Warm
(Y3O s en tx eq_refl eq_refl eq_refl Marks)Kglobal
(YiR start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)
Fetch Call).
- destruct Context85 as(head & cell & dir & floor & packet & stop & Gs & O & BA & Low & Older).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yub s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len & _ & _ & Mod & _).
pose proof(YjS input ctxt s0 k sys _ s D Sys Site)as HandlerOrigin.
assert(LocalG:Ybq s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Gs)(conj(proj1(proj2 Gs))(fun _ _=>eq_refl))). }
exact(YlhX input ctxt s0 k lower sys s en u bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M0(Qau.Yad guestAst _ s0 D)Sys Dispatch Time U P SP Nib HandlerOrigin Kpl PL Fr Sep
(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev)
(Yci s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl LocalG)
KeyGap After O BA Low Older(Y3O s en tx eq_refl eq_refl eq_refl Marks)Kglobal
(YiR start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)
Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(Yeol input ctxt s0 k main sys en u start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P(path_mapped _ _ _ _ M0 Sys)Dispatch Fetch
(conj Nest(conj J(conj(conj(proj1 Live)L)Ix))) (Located ev Ev)Order Floor Time
(YiR start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)
(Y56 msg tx s en eq_refl(conj Warm Fields))
(Y3O s en tx eq_refl eq_refl eq_refl Marks)
(Ysf s en bs tx msg fence first ev eq_refl(ResLog ev Ev))Call). }
destruct Both as(Records & Act & Slot & High).
pose proof(Ygn s en t tx msg(Ygl s en tx msg eq_refl)
(Ygn en u t tx msg Records(Ygl u t tx msg End)))as R.
split;[exact R|].
assert(Et:YD t ev)by(change(YD(Yl t)ev);rewrite End;exact Act).
intros child Active;unfold YD in Active,Et;rewrite Et in Active;injection Active as <-.
destruct(Located ev Ev)as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;split;[unfold Yj in Slot|-*;rewrite(f_equal memory End:memory t=memory u),Slot;exact Ptr|].
split;[|exact(conj Key Place)].
destruct Place as[->|Above];[rewrite(proj1 R);exact Field|].
unfold Yj;rewrite(f_equal memory End:memory t=memory u),(High _ Above);exact Field.
Qed.

 
Definition Yb8O(s t:S):Prop:=
exists j,source_work YI YU s=Some j /\
(YbM s t j \/ ~YbM s t j /\exists pc(op:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) /\
~Yer(Ybj(Ya2 s)pc)op /\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250)).

Lemma YgSg s t:
Ygwl s t ->~YeTW s t ->Yb8O s t.
Proof.
intros((j & Work & [Clean|(Non & pc & op & Pc & Fetch & Price & Writer & NoLog)]) & NoRead)NoLocal.
- exists j;split;[exact Work|now left].
- exists j;split;[exact Work|right;split;[exact Non|]].
exists pc,op;refine(conj Pc(conj Fetch(conj Price _))).
assert(A:~(w2n op=49 \/w2n op=63 \/w2n op=59)).
{ intro H;apply NoRead;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
assert(B:~(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255)).
{ intro H;apply NoLocal;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
cbn[Yfi List.In]in Writer;lia.
Qed.
End QbwJ.

Module Qa8r.
Import QcZI Qa4l Qad.
Import QGw.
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
Import Qdu QU QbGC QbwJ Qh8 Qep QT Qa1 Qdi QaK Qca QyC Qcz QiR Qak QaE Qa5 QQ Qcy Qbp Qab QaC QcO QaY Qac Qor QJ QN QBO Qay Qbj QqQ Qoc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yc4J(s t:S)tx msg bs:Prop:=
exists mid fin ep en z,
reached YU s Ybv mid /\Yl mid=Yl s /\
Ya mid(strlit "done")(n2w 1) /\evaluate(Ybv,mid)=(None,fin) /\
Yl t=Yl fin /\clock t=clock fin /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep Yky=Some(ValWord(n2w 0)) /\
reached Ybv mid YfB ep /\evaluate(YfB,ep)=(None,fin) /\
Yl en=Yl ep /\reached YfB ep Qcz.finish_body en /\
Yfe s en tx msg /\Yfe z t tx msg /\
(Yu1 z msg bs ->Yu1 t msg bs) /\
((exists rv,evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) /\Yl fin=Yl z) \/
(exists exn,evaluate(Qcz.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl fin=Yl u)).

Definition YSr(s t:S):Prop:=
exists pc(op:word 8)u,let en:=Ybj(Ya2 s)pc in
eval s(Ya7(strlit "ev")0)=Some pc /\eval en Yan=Some(ValWord(w2w op)) /\
~Yer en op /\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250) /\
reached YU s Yz en /\evaluate(Yz,en)=(None,u) /\
Yl t=Yl u.

Theorem YkzO(s t:S)tx msg bs:
mapped s ->evaluate(YU,s)=(None,t) ->Yal Yap t=true ->
(forall mid ep,Yl mid=Yl s ->evaluate(epilogue_call,mid)=(None,ep) ->Yfe mid ep tx msg) ->
Yce t ->
(exists hp,Yo t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
Yb8O s t ->Yc4J s t tx msg bs \/YSr s t.
Proof.
intros M Run Again Restore Stack Heap(j & W & [(mid & fin & k & Select & Done & Frame & Finish & _ & End & _)|
(Non & pc & op & Pc & Fetch & Price & Kind)]).
- left.
pose proof(reached_root YU s)as Iter.
destruct(YaR0 _ _ _ _ _ _ _ _ Iter Run)as(x & y & [= <-] & Sq & Body & Final).
destruct(Ya3 _ _ _ _ Body)as(m & A & B).
change(evaluate(Ygf,Ya2 s)=(None,m))in A.
rewrite Select in A;injection A as <-.
change(evaluate(Ybv,mid)=(None,y))in B.
rewrite Finish in B;injection B as <-.
assert(Site:reached YU s Ybv mid).
{ eapply reached_child;[exact Sq|apply seq_right_run;exact Select]. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Final in Again;destruct(YeF _ Again)as(ww & Test & Pos & _).
pose proof(YcI s fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
destruct(YafT mid fin Done Finish)as(ep & _ & Epi & [(Stop & _)|(Test & At & Arm)]);[contradiction|].
pose proof(YP _ _ _ _ Epi(path_mapped _ _ _ _ M Site))as Me.
destruct(YcIo ep fin Me Arm)as(en & z & Same & Visit & Exit).
pose proof(Ygn s mid en tx msg(Ygl s mid tx msg Frame)
(Ygn mid ep en tx msg(Restore mid ep Frame Epi)(Ygl ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:Yfe z t tx msg /\ (Yu1 z msg bs ->Yu1 t msg bs)).
{ destruct Exit as[(v & R & Eq)|(ex & R & h & u & H & Catch & U)].
- apply(YdQs z t tx msg bs(YP _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YdQs z t tx msg bs(YP _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final)
(conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
- right.
destruct(Ynt s t j(proj1 M)Run W)as[Clean|(q & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
exists pc,op,u;exact(conj Pc(conj Fetch(conj Price(conj Kind(conj
(YlC _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W Non Pc)(conj Call End)))))).
Qed.
End Qa8r.

Module Qbdt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD QrK.
Import QalQ QuV QaR Qbm QaNl.
Import QasL Qr3 QatP QoU QaKA QQO Qep QQ QaA Qaoq.
Import QN Qac.
Local Opaque evaluate Yi.
Import QbGt Qp7 Q8u QlV QcH QjB Qas Qb9 QvN Qvg Q8L Qpa QaS QQ Qah Qmd.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R := (fun s prior=>YqY s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Local Abbreviation Rows := (fun s L=>Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Lemma Yb8C prior :
R y prior ->YPF lo prior ->
exists L,Rows y L /\ (forall r,List.In r L ->YfM prior(Yv r)).
Proof.
intros State Floor.
pose proof State as(rn & rows0 & Key & Cap & Dir & Hist & RM & OH & Ext & Cover).
destruct(YdQ7 prior rows0)as(L & I).
exists L;split.
2:{ intros q InL;exact(proj2(proj1(I q)InL)). }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+ intros q Hit;exact(Each q(Sub q Hit)).
+ intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+ intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.

Lemma YeY3 prior:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(epilogue_call,x)=(None,y) ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Run Rm.
destruct(Y7I x y(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
+ exact(YHZ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+ apply(YHZ w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YHZ x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yak2 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

Lemma Ya8j prior owns b len:
R x prior ->YZ x bs tx msg fence first owns ->owns b len ->
YHF x y log ->
(forall h q,Yo x h ->Ybb x h q ->YfM prior(Yv q) ->
forall c k,YV q c k ->YS b len c k) ->
(forall a,YA b len a ->memory y a=memory x a) /\
(forall h q,Yo y h ->Ybb y h q ->YfM prior(Yv q) ->
forall c k,YV q c k ->YS b len c k).
Proof.
intros Rm Rt O Pass Clear.
assert(Sep:YEC x tx log b len).
{ intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ d m S).
}
pose proof(YaSg x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(YfM prior)Rm Rt O Sep(fun _ T=>T)Clear)as G.
destruct Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
destruct(Pass b len _ Lo Size FitAll G)as(Next & Keep).
split;[exact Keep|]. intros hp r;exact(YfeI y log b len _ hp r Next).
Qed.
End Replay.

Import Qh0 QXe QcX.
Import Parameters.
Theorem YfaW {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
evaluate(epilogue_call,x)=(None,y) ->YjD x y ->YHF x y log ->
Yb1 x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
exists ws item,YaA x ws item /\YaA y ws item /\YjX pl bs msg item.
Proof.
intros M Low Before After Ord Run(_ & _ & Dom & Mono)Pass Preserve
(ws & item & L & Work & PW & Placed & Loc & C & Gap & prior & (rn & State) & Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YeY3 x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Reg Before After Run Rx)as Ry.
destruct(Yb8C y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' & Rows & Only).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YR bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early /\len=span) \/YnD ws item b len ->
(forall a,YA b len a ->memory y a=memory x a) /\
(forall top r,Yo y top ->Ybb y top r ->YfM prior(Yv r) ->
forall c k,YV r c k ->YS b len c k)).
{ intros b len O.
refine(Ya8j x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(Ya6 x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ exact(Away _ _ _ _ E Seg).
+ pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YS,early,span in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+ pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YS in *;tauto. }
assert(New:YaA y ws item).
{ pose proof Ry as(_ & _ & _ & _ & _ & _ & (stop & os & fs & wm & Ptr & Align & Bound & _) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(Yh4 x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(Yao _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+ intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YNO y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YS in *;tauto.
Qed.
End Qbdt.

Module QcHe.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qig QcH QbOB Qqx QnJ Qto Quy Qas QT Qoq Qep Qah QIh QU QR6 QaK Qa1 Qbj Qap Qca Qox QbE QdL Qa5 QQ Qup QaQ Qcy Qab QaC QcO Qcf Qaf QJ Qcn Qac Quf Qblq Qaa Q6C QN Qaq QG Qad QcX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbGE Qzr QvN Qvg QjB QCE Qakg QaD Qjf QBL.

Import Qh8 Qav QeO QfF QbF QcO QN QQ Qni Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qtj QbM QaE.
Import QaKA QuV Qr2 Qas QaD.
Import QdO Q8y.
Lemma Ylly {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->Yce t ->evaluate(Ywz,s)=(None,t) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Ms Stack Run Storage.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(YsT en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(J:forall key,List.In key Qakg.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(YiR start u(set_locals(locals s)u)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl).
destruct(YiR start s en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Storage)
as(ws & item & Ls & Work & PW & Placed & Loc & Cx & SepL & Rows).
clear A. pose proof Cx as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold Yo in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory en a)by(intros;apply Words;change(w2n Yy)with scratchStart in Max;lia).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:Yo u hp)by(unfold Yo;rewrite Keys;[exact H|unfold Yie,Ylu;cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(YgX en u ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cx Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(Yv0 en u hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;unfold Yie,Ylu;cbn;tauto|apply Keys;unfold Yie,Ylu;cbn;tauto|exact D|exact B|exact W]. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yh4 en u hp hp ws item R(N.le_refl _)_ D B _).
* set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao(strlit "ws")allow _(Ymd,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
* intros c len q Seg Fit;apply W.
pose proof(Ykw en hp ws item L R c len Seg)as(_ & _ & End).
unfold YA in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(Yqk en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
* apply Keys;unfold Yie,Ylu;cbn;tauto.
* apply Keys;unfold Yie,Ylu;cbn;tauto.
* intros q Cell;apply W;exact(Ysq en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.
End QcHe.

Module Qdux.
Import Qac QU QaE QJ QwA Qqk.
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
Import QN Qap QQ QaL Qcj Qpb Qm4 QbQ Qtj Qvk Qas QabO Qet QY QT Qcil Q9E QalU QOg QcW QKc Qcz QeX Qf7 QTV Qcf QaJM Q9R Qni QdO QbM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qa5v Qvg QaD Qow Qm5.
Theorem YlmB {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Ya0 s child rec ->Yiq s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->YSJ s parent ->YG parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->Yab s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->C s ->
(forall u,Yl u=Yl(Ye2 s parent previous) ->
reached finish_body s YdO u ->YD u parent ->Ya u(strlit "kind")kind ->
Ya u(strlit "child")child ->Ya u(strlit "msg")message ->mapped u ->G u ->C u ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->Ycn u bs tx msg fence first[(parent,previous)] ->
Ycp u parent previous ->Yt2 u parent fence ->
forall p v o,(p=Yji \/ p=YkE) ->reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->C v) ->C t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
intros Layout Before After Cs Arms.
refine(YlmE initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After
s t child rec parent previous kind message result M Cs Stack Link Kind Fr Flow Run _).
intros u Frame At Ev Ki Ch Ms Off Size Mu Lu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
split;[exact(Arms u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok)|].
intro Eq;subst o.
exact(Ydje head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm).
Qed.
End Qdux.

Module QctM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcH Qakg QvN QCE Qvg Qa5v Qas QY Qyl Qa2 QT7 Q6d QBk QuS Qap QahF Qm4 QaD Qbr QdL QQ QUq QwA QgR Qqk QR5 Qamb QN Qaq QBl Qad Qbo QRe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.


Import QcH Qakg QvN QCE Qvg Qa5v Qas QY Qyl Qa2 QT7 Q6d QBk QuS Qap QahF Qm4 QaD Qbr QdL QQ QUq QwA QgR Qqk QR5 Qamb QN Qaq QBl Qad Qbo QRe Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcH Qakg QvN QCE Qvg Qa5v Qas QY Qyl Qa2 QT7 Q6d QBk QuS Qap QahF Qm4 QaD Qbr QdL QQ QUq QwA QgR Qqk QR5 Qamb QN Qaq QBl Qad Qbo QRe Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnStorage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Lemma Yll3(a b:state 64 F)hp stop:
table_heap_frame a b hp stop ->
(forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
Layout a ->Layout b.
Proof.
intros Frame Keep(ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof Frame as[Ptr Hb Align Span BG TG D B W].
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & ptr & old & fresh & warm & Lay & Sep).
pose proof Lay as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold Yo in Ptr;rewrite H in Ptr;injection Ptr;auto).
assert(ptr=hp)by(unfold Yo in Ptr;rewrite P in Ptr;injection Ptr;auto).
subst h ptr.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(YgX a b ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(Yv0 a b hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Ls Rows Frame
(fun k I=>Keep k(or_intror I))Before After). }
split.
+ exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj L _)))).
refine(Yh4 a b hp stop ws item R(proj1 Span)_ D B _).
* apply Keep;now left.
* intros c len q Seg Fit;apply W.
pose proof(Ykw a hp ws item L R c len Seg)as(_ & _ & End).
unfold YA in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists stop,old,fresh,warm;split;[|exact Sep].
refine(Yqk a b bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Hb Align Span BG TG D B _).
intros q Cell;apply W;exact(Ysq a bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay q Cell).
Qed.

Lemma Ylnl(s t:state 64 F)ev rec:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yll3 s t hp top _ _ Ls).
2:{ intros k I;refine(YbD k _(Ybw k 8)Yn7 _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.

Theorem Yfa5(s t:state 64 F)p ev rec r:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->Layout s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Layout t.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
pose proof(Ylnl s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
apply(YcbQ start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t D B);[|exact Low|exact GU].
intros k I;refine(YbD k _(Ybw k 8)(Yyo p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
End ReturnStorage.
End QctM.

Module QcHf.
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
Import QaA Qa6Q QaV2 QaNl QgW Qcj QT Qa2 QU QqH Qqa Qp7 Qap QaD QQ Qbf9 QaH QbW Qayq QN Qaq Qar Qay Qad Qbm.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Lemma Yd60 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L child bound account storage ret:
mapped s ->w2n log+YH<=w2n tx ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Ch Fr Access Links Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(YaQ YI(Yh guestFn_rollback_child_access)s)as(k & Work).
destruct(YagV s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Work)
as(_ & Own & Keep & _ & hp & o & f & Initial & Cold).
pose proof Initial as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _ & Gr0 & _).
assert(Mutable:YagJ s t tx hp).
{ intros off r I Slot R b len a Seg Cell.
destruct(YUJ off I)as(spec & Tin & _ & Eq);subst off.
destruct(Ybg s tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q(o++f))by(apply in_or_app;right;rewrite E;apply in_elt).
assert(q=r)by(apply(Ya6 s hp hp q r(proj1(proj1 Gr0 q(in_or_app _ _ _(or_introl Iq))))(proj1 R));congruence).
subst q;apply Cold;do 3 right;exists r,b,len;auto. }
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys;exact H).
pose proof(N.le_refl(w2n hp))as Grow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp hp RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t hp top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(YaBp t hp _ O _(fun b len Own=>or_introl Own)Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name _;apply Keys.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End QcHf.

Module QcZ3.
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
Import QcHf QlV QcH QvN Qvg Q8y Qa5v Qas QgW Qcj QFK QT Qa2 QU QsA QBk Qap QaE QaD QQ QgR Qqk Qbf9 QaH Qac QN Qaq Qay Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.


Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Lemma YhtC(s t:state 64 F)child bound account storage ret:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Run(ws & item & L & Work & PW & Placed & Loc & C & Gap & Rows).
pose(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)s)as(k & Debit).
destruct(YagV s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_ & Own & Keep & _).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;left;right;right;right;right;right;split;reflexivity.
+ unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))Own).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(proj1 C)as(hp & H & A & Cap & Low & R).
exists hp;split;[unfold Yo;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(Yh4 s t hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
- exact(Yd60 s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After Rows Ch Fr Access Links Run).
Qed.

Lemma Yflx(s t:state 64 F)child bound account storage:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Move:forall a b:state 64 F,Yl b=Yl a ->Layout a ->Layout b).
{ intros a b;apply(YiR start a b bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
apply(Move last(set_locals(locals s)last)eq_refl).
exact(YhtC en last child bound account storage ret M Name Fr
(Yh5 s en bound child account storage eq_refl Access)Links Body(Move s en eq_refl L)).
Qed.

Lemma YhbL(s t:state 64 F)ev:
mapped s ->YD s ev ->YG ev ->evaluate(Ynh,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Ev Fr Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YcbQ start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t D B).
- intros k I;refine(YbD k _(Ybw k 8)Ynh _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
- intros a Bound;apply(YKC s t ev None(proj1 M)Ev Run).
intros i I;apply Ypy;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia].
Qed.
End Storage.
End QcZ3.

Module Qduy.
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
Import Qvg QctM QcZ3 Qas QgW Qcj QY Qyl QWy QU QBk QZ Qap QaE QbQ Qm4 QaD Qpb QQ Qqk QaH QN Qay QV2 Qcd QRe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Theorem YllS {F}(start s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->C u ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->C t.
Proof.
intros builder C BL LT Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Cu Run Flow.
assert(Valid:YxA u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YP _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(Yflx start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru(Ym7 s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YhbL start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(Yfa5 start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
c t Yy8 parent previous r(or_introl eq_refl)Mc Fr Ic FC Cc End Flow).
Qed.
End Qduy.

Module Qbpz.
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
Import QabO Q9E QU Qm5 QoU Qap Qf7 Qm4 QQd QQ QgR QP2 QxN QTV Q9B QeX QN QbaU Q8r QKb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yaxx {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
forall hp old fresh warm,YUE u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
evaluate(Yc0,u)=(None,t) ->
forall q, (YaiM bs tx msg((old++fresh)++warm)parent fence q \/
(w2n q+8<=w2n hp /\forall b len,YcJ u parent b len ->w2n q+8<=w2n b \/w2n b+len<=w2n q)) ->
memory t q=memory u q.
Proof.
intros C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Run q Q.
set(Extra:=fun a:word 64=>w2n a+8<=w2n hp /\forall b len,YcJ u parent b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
set(R:=fun a=>YaiM bs tx msg((old++fresh)++warm)parent fence a \/Extra a).
assert(Sites:Yiy u parent R /\Yuh u R).
{ refine(Yb7f u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Extra R(fun _ H=>H) (fun _ H=>proj1 H)_ _).
- intros l data cap Slot Data Cap Fit Low a(_ & Away).
apply(Away data(8*cap));right;exists l,cap;auto 8.
- intros b len Seg a(_ & Away);apply(Away b len);now left. }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
pose proof(YbRa u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|[B _]];[exact(YbvM u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia|now left]. }
assert(Away:forall a,R a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Low]|[Low _]].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply Ypy;[exact Fr|cbn in J;intuition lia|lia]|
apply Ypy;[exact Fr|lia|lia]]. }
exact(YbzN u t parent child hp R M Fr Gap(proj1(proj1 I))Ch Ptr Limit Band
(or_introl(or_introl(or_intror eq_refl)))Away(proj1 Sites)(proj2 Sites)Run q Q).
Qed.
End Qbpz.

Module Qb3x.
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
Import QaA QcH QjB Qh0 QaBF QvN Q8L Q8u Qvg Q9E Qbpz Qas QY Qa2 QU Qm5 QKl Qqa Qp7 QoU Qap Qf7 Qm4 QaD Qj8 QdL QQ QTV Qcn QeX Qbf QaG QN Qaq Qar QaxV Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaA QcH QjB Qh0 QaBF QvN Q8L Q8u Qvg Q9E Qbpz Qas QY Qa2 QU Qm5 QKl Qqa Qp7 QoU Qap Qf7 Qm4 QaD Qj8 QdL QQ QTV Qcn QeX Qbf QaG QN Qaq Qar QaxV Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Yd0y {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,Y5W bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->
Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(YbEm s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.

Definition Yc02 {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,Yba start ws /\w2n pl+64<=w2n ws /\
Yb7 s ws bs /\YjX pl bs msg item /\
YbB s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ygj bs pl bo tx log msg fence L item /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L /\
Yat(YcJ s parent)item /\
(forall r,List.In r L ->Yat(YcJ s parent)r).

Theorem YhcN {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
w2n log+YH<=w2n tx ->
Yc02 start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(Yc0,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After
(ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows & ItemAway & RowAway)E.
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
pose proof(Yaxx s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(YabK s t hp M H A Max E)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbD k _(Ybw k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yat(YcJ s parent)r ->
forall b len a,YV r b len ->YA b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YA in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YS in Clear;lia. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
refine(Yd0y s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
+ apply Early;unfold YA in B;lia.
+ apply Early;unfold YA in T;lia.
+ apply LK;right;right;now left.
+ apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(Ycu s hp _ _ _ _ Rep Base Wide b len S)))).
+ apply Early;unfold YA in J;lia. }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yh4 s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YA in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(Ykw s hp ws item Low C0 b len(or_intror Seg))))).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK).
Qed.
End Qb3x.

Module Qb3y.
Import QY.
Import asm.
Import QbA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qig QcH QbOB Qqx QnJ Qto Quy Qas QT Qoq Qep Qah QIh QU QR6 QaK Qa1 Qbj Qap Qca Qox QbE QdL Qa5 QQ Qup QaQ Qcy Qab QaC QcO Qcf Qaf QJ Qcn Qac Quf Qblq Qaa Q6C QN Qaq QG Qad QcX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import QbGE Qzr QvN Qvg QjB QCE Qakg QaD Qjf QBL.

Import QN QU Qap QQ QJ QZ QaE QaL QbU Qqk Qcj Qpb Qm4 QbQ Qa2 QuS QQ9 QbV Qbw Qb3j Qtj Qvk Qni QbM Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbo QdO QOg Qj8 Qae.
Import QatP QoU Qp7 QjA Qa5v QbW Qar QaG.
Lemma switch_packet_live {F}(a b:state 64 F)parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
Yl b=Yl(Ye2 a parent previous) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
packet_live a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live b b parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Eq Before After Live.
destruct(YJ1 a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)
as(L & Rows & Clear).
assert(Mem:memory b=memory a)by exact(f_equal(@memory _ _)Eq).
assert(Keep:forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Eq : globals b=globals(Ye2 a parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,Ylu,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Keys:forall k,List.In k Ylu ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(Post:Ybs b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & wm & Ptr & Al & Max & _) & _) & _).
refine(Yv0 a b hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact Ptr|unfold Yo;rewrite Keys;[exact Ptr|cbn;tauto]|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|intros;now rewrite Mem].
- intros k I;apply Keep;right;apply in_or_app;now right. }
destruct Post as(prior & (rn & State) & Low).
exists prior;split;[exists rn,L;exact State|split;[exact Low|]].
intros hp r P R Reg.
destruct State as(_ & _ & _ & _ & (top & os & fs & wm & Lay) & _ & Ext & Cv).
destruct(Cv _ Reg)as(q & J & Addr).
pose proof(proj1(proj1(proj1(Ext top os fs wm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
assert(q=r)by exact(Ya6 b top hp q r Q R Addr);subst q.
intros base len c k Alloc;apply(Clear r J base len c k).
unfold YcJ,Yef,Yj in *;now rewrite Mem in Alloc.
Qed.
End Qb3y.

Module QcHg.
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
Import QaA QcH QjB Qh0 QaBF QvN Q8L Q8u Qvg Q9E Qbpz Qas QY Qa2 QU Qm5 QKl Qqa Qp7 QoU Qap Qf7 Qm4 QaD Qj8 QdL QQ QTV Qcn QeX Qbf QaG QN Qaq Qar QaxV Qad Qae.
Open Scope N_scope.
Import Qb3x QbXP Qbdt QatP Qaoq QuV QbW Qr3 QaR.
Lemma YeO6 {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
(forall ws item,Yb7 s ws bs ->YjX pl bs msg item ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yat(YcJ s parent)item) ->
Yc02 start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder(ws & item & L & Work & PW & Pl & Loc & C & Gap & prior & (rn & State) & Floor)
(other & Live & _ & Clear)Sep.
destruct(YdBt s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L State))Live)as(small & Meet & Spec).
assert(Low:YPF lo small)by(intros p R;exact(Floor p(proj1(proj1(Spec p)R)))).
destruct(Yb8C s bs pl rows n bo arr tx log address builder msg fence first lo small Meet Low)
as(L' & Rows & Only).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(ExtY top os fs wm Layout)))as Each.
exists ws,item,L';refine(conj Work(conj PW(conj Pl(conj Loc(conj C(conj _(conj Rows(conj(Sep ws item Pl Loc C)_)))))))).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
destruct State as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct(Cv _(proj1(proj1(Spec _)(Only r I))))as(q & J & Eq).
pose proof(proj1(proj1(proj1(Ext top os fs wm Layout))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(Each r(in_or_app _ _ _(or_introl I))))as R.
assert(q=r)by exact(Ya6 s top top q r Q R Eq);subst q.
apply(Gap b len c k);[do 7 right;exists r;auto|exact S].
- intros r I;exact(Clear top r(proj1 Layout)(proj1(Each r(in_or_app _ _ _(or_introl I))))
(proj2(proj1(Spec _)(Only r I)))).
Qed.
End QcHg.

Module QcHh.
Import QBk.
Import Qac QU QaE QJ QwA Qqk.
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
Import QN Qap QQ QaL Qcj Qpb Qm4 QbQ Qtj Qvk Qas QabO Qet QY QT Qcil Q9E QalU QOg QcW QKc Qcz QeX Qf7 QTV Qcf QaJM Q9R Qni QdO QbM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qa5v Qvg QaD Qow Qm5.
Import QaXU Qdux Qduy QctM QGm QuS Q8r Qyl.
Import Qb3x QoU.
Import Qb3y QcHg QatP Qar Qh0 Q8L QjB.
Section Child.
Context {F:Type}(initial head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.

Definition YhbT(s:state 64 F):Prop:=
forall child rec parent previous kind message,
Ya0 s child rec ->Yiq s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->YG parent ->Yjs s bs tx msg fence first parent ->
forall u,Yl u=Yl(Ye2 s parent previous) ->
reached finish_body s Yc0 u ->YD u parent ->Ya u(strlit "child")child ->
mapped u ->G u ->C u ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->Ycn u bs tx msg fence first[(parent,previous)] ->
Ycp u parent previous ->Yt2 u parent fence ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->
forall c,evaluate(Yc0,u)=(None,c) ->
forall ws item,Yb7 u ws bs ->YjX pl bs msg item ->
YbB u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
~Yat(YcJ u parent)item ->C c.

Theorem YlmD(s t:state 64 F)result:
mapped s ->G s ->C s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Y7i bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
(forall rec parent,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->memory s rec=panSem.Word parent ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) ->
YhbT s ->C t.
Proof.
intros M Gs Cs BL LT Pl Bo(Joint & child & rec & parent & previous & kind & message & Stack & Link & Kind &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog)Flow Run Live Merge.
refine(YlmB head s t child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb
M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo Chain Pk Logs Floor Flow Run BL LT Cs _).
intros u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YllS initial s u v child parent previous o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
BL LT Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero ltac:(now rewrite Mem,Dom,Byte)Lu Arm Ok).
- unfold YkE in Arm,Site.
destruct(YoZ Yc0 YtA _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & End).
pose proof(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as LogsU.
assert(Lc:C c).
{ destruct(classic(C c))as[Done|Bad];[exact Done|].
pose proof(switch_packet_live s u parent previous bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96)Frame BL LT(Live rec parent(proj1(proj2 Stack)) (proj1 Link)))as Safe.
assert(Layout:Yc02 initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
{ refine(YeO6 initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Lu Safe _).
intros ws item Placed Loc Prefix;apply NNPP;intro Conflict;apply Bad.
exact(Merge child rec parent previous kind message Stack Link Kind Above Fr Rlog u Frame
(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Ev Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ ws item Placed Loc Prefix Conflict). }
exact(YhcN initial u c child parent previous bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96)kb Mu Fr Above Ch Iu Cu Pu LogsU Fu LT Layout Succ). }
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu LogsU Fu)as Sites.
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yzi;cbn;tauto);exact Zero).
exact(Yfa5 initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb BL LT
c v YtA parent previous o(or_intror eq_refl) (YP _ _ _ _ Succ Mu)Fr Ic ZeroC Lc End Ok).
Qed.
End Child.
End QcHh.

Module QciM.
Import Qcf Qag.
Import Qcc.
Import Qb95 Qbro QatP.
Import Qcs4 QZe.
Import QasL.
Import QalQ.
Import Qbwn.
Import QTj.
Import Qb9.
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
Import QN QQ Qtj Qas QT Qcz Qni QdO.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaR QaXU QdA QY Qpa Qr2 QaD Qb3n Qac QJ QLE Qc5 Qh8 Qa1 Qep QyC QqQ Qah QcO QU QiR Qoc.
Import QbGC Qvg Q8y Qbdt QcHe.
Import QcHh Qpx Qazo Qqx QaCh QGm Qcj QcW Qvk QaL Qpb.
Import QaA Qbpy.
Section StorageFinish.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=F).
Let Layout := (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YlmV(x:state 64 F):Prop:=
forall child rec parent previous kind message rest,
YaK x child rec((parent,previous)::rest) ->
Yiq x rec parent previous kind message ->kind<>n2w 2 ->
Ybf x parent msg /\holds(suspended_output parent rec)(memory x) /\
Yjs x bs tx msg fence first parent.

Definition Yhby(x y:state 64 F):Prop:=
forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv x YfB ep ->
evaluate(YfB,ep)=(None,y) ->Yl en=Yl ep ->reached YfB ep Qcz.finish_body en ->
mapped en ->G en ->Layout en ->YjD x en ->
((exists rv,result=panSem.Return rv /\Yl y=Yl z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
Layout z \/
(YlmV x /\
(forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->Layout z) /\
(Y7i bs pl rows n bo arr tx log buf msg fence first en ->
(exists child rec parent prev rest,YaK x child rec((parent,prev)::rest) /\Y8s x parent msg) ->
YhbT start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en)).

Theorem YhbM(x y:state 64 F):
mapped x ->G x ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->Ya x(strlit "done")(n2w 1) ->
evaluate(Ybv,x)=(None,y) ->~Ya y(strlit "go")(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(exists pre,Yl x=Yl(dec_clock pre) /\clock x<=clock pre /\
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre /\
YbL start pre /\
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)) ->
Yce y ->Layout x ->Yhby x y ->Layout y.
Proof.
intros M Gx Lx Fit Before After Low Addr Done Run Go Pl Bo(pre & X & Cut & Sep & Buffer & Joint)Stack Cx Child.
destruct(YafT x y Done Run)as(ep & _ & Epi & [(Stop & _)|(Test & At & Arm)]);[contradiction|].
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(YfaW start x ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
M Low Before After Addr Epi High Pass Pres Cx)as(Ce & ws & item & Old & New & Loc).
pose proof(YP _ _ _ _ Epi M)as Me.
destruct(YcIo ep y Me Arm)as(en & z & Same & Visit & Exit).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact Me).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
assert(Move:forall a b:state 64 F,Yl b=Yl a ->Layout a ->Layout b).
{ intros a b;apply(YiR start a b bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After). }
assert(Cen:Layout en)by exact(Move ep en Same Ce).
assert(Body:forall result,
((exists rv,result=panSem.Return rv /\Yl y=Yl z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->Layout z).
{ intros result Flow Eval.
destruct(Child ep en z result Epi Test At Arm Same Visit Men Gen Cen Hentry Flow Eval)as[Direct|(Fields & Create & Msg)];[exact Direct|].
pose proof(Ytk start pre x X Cut Buffer)as Bank.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:YdUC bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)).
{ split;[exact(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L & O & R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(YyU x ep en bs tx msg Replay(Yx8 ep en bs tx msg Same))as Ext.
pose proof(Ypw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(YeA x ep en bs tx msg fence first Pres(Ya1 ep en bs tx msg fence first Same))as Reservations.
pose proof(YbAz x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Ybh4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(YbHx x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct(YeP5 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen)))ReservedWords(Yaba x ep en log Same Pass)Seed
(Ye4j bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Saved))
as[(Entry & Back)|(ptr & Cur & Tag)];[|exact(Create ptr Cur Tag)].
refine(YlmD start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
en z result Men Gen Cen Before After Pl Bo Entry _ Eval _ _).
3:{ intros child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict.
pose proof(proj1(proj2 St))as Cur.
destruct(Back rec parent Cur(proj1 Link))as((kid & prev & rest & Chain) & Preserved).
assert(BeforeMsg:w2n bs<=w2n msg).
{ pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _);lia. }
assert(Bad:Y8s x parent msg).
{ exact(YjY7 x ep en u parent previous bs tx msg fence first pl ws item Same Frame Old New Loc BeforeMsg Rlog Cu
(fun b len A=>proj1(Preserved b len A))w q(proj1 Prefix)Conflict). }
exact(Msg Entry(ex_intro _ kid(ex_intro _ rec(ex_intro _ parent(ex_intro _ prev(ex_intro _ rest(conj Chain Bad))))))
child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict). }
2:{ intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child & prev & rest & Chain) & Preserved).
assert(Reg:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(Yc0X x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)
M ltac:(lia)Addr Low Reg Before After Epi Same(Yaba x ep en log Same Pass)Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))). }
destruct Flow as[(v & E & _)|(v & E & _)];[left|right];exists v;exact E. }
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & H & Catch & U)].
- exact(Move z y Frame(Body _(or_introl(ex_intro _ rv(conj eq_refl Frame)))Return)).
- pose proof(Body _(or_intror(ex_intro _ exn(conj eq_refl(ex_intro _ h(ex_intro _ u(conj H(conj Catch U)))))))Throw)as Cz.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YP _ _ _ _ Throw Men)).
apply(Move u y U).
refine(Ylly start h u bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Mh _ Catch(Move z h H Cz)).
destruct Stack as(ev & rec & Fr & Lo & Gap & St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YhF y u ev rec);[|exact St].
change(Yx(Yl u)=Yx(Yl y));now rewrite U.
Qed.
End StorageFinish.
End QciM.

Module QTz.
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



Import Quj QGm Qpa QciM QdA Qcj QY QiR QcW QZ Qap Qak Qcc QaE QaL Qkv Qac QN QoJ Qvk Qae.
Import QGw Qaf6.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition Ybic {F}(x:state 64 F)bs tx msg fence first parent rec:Prop:=
Ybf x parent msg /\holds(suspended_output parent rec)(memory x) /\
Yjs x bs tx msg fence first parent.

 



Definition Yq9 {F}(s en:state 64 F)child rec parent prev kind message rest:Prop:=
YaK s child rec((parent,prev)::rest) /\Yiq s rec parent prev kind message /\
kind<>n2w 0 /\YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\
w2n child+280<=w2n prev /\YG parent /\w2n prev+104<=w2n parent /\
YD en child /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
Yiq en rec parent prev kind message.

Lemma YWR {F}(start x ep s:state 64 F):
YbL start x ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl s=Yl ep ->YjD x s ->
exists child rec parent prev kind message rest,Yq9 x s child rec parent prev kind message rest.
Proof.
intros(child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf)
Test Same Protection.
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold YD in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(
change(FLOOKUP(globals(Yl ep))(strlit "cur_cont")=Some(ValWord rec));rewrite <-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->Yj s rec i=Yj x rec i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia. }
assert(Nz:Yj x rec 16<>panSem.Word(n2w 0)).
{ unfold Yky in Test;cbn[eval]in Test.
destruct(eval ep(Ya7(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(Ym5 _ _ _ _(Ydy ep _ rec 16 Ce)L)as E.
change(Yj(Yl ep)rec 16=panSem.Word tag)in E;rewrite <-Same in E.
change(Yj s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(Yc1j x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).
exists child,rec,parent,prev,kind,message,rest.
refine(conj(conj Act(conj Cur Ch))(conj Link(conj Nk(conj Fc(conj Rlo(conj Ord(conj Gap(conj Fp(conj Gp _))))))))).
split;[unfold YD;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|]].
unfold Yiq;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link.
Qed.

Lemma Yj5L {F}(s x en:state 64 F)child rec parent prev kind message rest:
Yl x=Yl s ->Yq9 x en child rec parent prev kind message rest ->
Yq9 s en child rec parent prev kind message rest.
Proof.
intros Frame((Ev & Cur & Chain) & Link & More).
pose proof(f_equal(@memory _ _)Frame:memory x=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals x=globals s)in Ev,Cur.
split;[exact(conj Ev(conj Cur(Yim x s _ _ _(eq_sym Mem)Chain)))|].
unfold Yiq,Yj in Link;rewrite Mem in Link;exact(conj Link More).
Qed.

Lemma YkLI(s x en:state 64 HostMemory.HostMemory)parent tx msg bs:
Yl x=Yl s ->YG parent ->YjD x en ->
Yfe s en tx msg ->Yxz s parent msg bs ->Yxz en parent msg bs.
Proof.
intros Frame(Low & Roof & _) (High & _) (Root & _) (pm & addr & Slot & Field & Key & Where).
assert(Keep:forall p,w2n parent<=w2n p ->memory en p=memory s p).
{ intros p P;rewrite High;[exact(f_equal(fun z=>memory z p)Frame)|change(w2n Yy)with scratchStart;lia]. }
exists pm,addr;split;[|split;[|exact(conj Key Where)]].
- unfold Yj;rewrite Keep;[exact Slot|].
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- destruct Where as[->|Top];[now rewrite Root|].
unfold Yj;rewrite Keep by lia;exact Field.
Qed.
End QTz.

Module QcHi.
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
Import QaEI Q9E QCq QY Qanj Qaor QU Qxo Qyr Q82 Qm5 QZ Qap Qf7 Qm4 QQd QQ Q1j QP2 QxN QqM Qjz QTV QbA Q3t QeX QN QbaU QKb Qbl Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Theorem Yfb4 {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,t) ->
forall a,Y3a parent a ->memory t a=memory u a.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor Run.
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/Y3a parent a).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n parent+112 \/w2n parent+280<=w2n a).
{ intros a[->|[->|Hi]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->w2n parent<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros i J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Log:Yiy u parent P).
{ destruct(Logs u eq_refl hp old fresh warm L)as(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(i & J & ->)|Span];specialize(High _ A).
- cbn in J;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:Yuh u P).
{ pose proof(Yb5S u parent previous(Yev u parent previous Pk))as Own0.
destruct Pk as(tab & kk & nn & oo & cc & sz & st & Htab & _).
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
assert(D0:Qanj.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yc0w u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yb5t u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(Yas1 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A.
exact(Yc10 u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yajn u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite <-Etab;unfold Y8;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(YddO u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:Ymt en tab keys nodes ord cap size stride).
{ refine(YSZ u en tab keys nodes ord cap size stride R(YbN _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a A;specialize(High _ A).
destruct Order as(Floor0 & O & N & Kt & Tab).
split;[change(w2n Yy)with scratchStart;lia|unfold YEm,Ysv;lia]. }
intros a W.
exact(YbzN u t parent child hp P Mu Fr Above(proj1(proj1 I))Ch Ptr Limit
(fun p H=>or_intror(High p H)) (or_introl eq_refl)Away Log Union Run a(or_intror W)).
Qed.
End QcHi.

Module Qcas.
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
Import Qd6 QaEI Qgb QY QT Qyl QT7 QBk QuS Qap QahF QjE QoK QaE Qm4 QaV Qa0 QQ QUq QYE QwA Q8F QdX Qqk QR5 QwM Qcf QJ Qamb Qjt QN QRe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ydez ev a:YG ev ->Y3a ev a ->
w2n ev<=w2n a /\(forall i,i<=232 ->i<>112 ->a<>(ev+n2w i)%w).
Proof.
intros Fr Where.
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a).
{ destruct Where as[->|Hi];[left;apply frame_offset;[exact Fr|lia]|now right]. }
split;[lia|intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite(frame_offset ev i Fr ltac:(lia))in Eq;lia].
Qed.

Lemma YgIZ {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall a,Y3a ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
intros a Watch;destruct(Ydez ev a Fr Watch)as(Above & Off).
assert(Free:YaTn ev a)by(intros i I;apply Off;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YfQk {F}(s t:state 64 F)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,Y3a ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(YgIZ en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(YgIZ en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YkMX {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
forall a,Y3a ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros a Watch;destruct(Ydez ev a Fr Watch)as(Above & Off).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem YdGL {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,Y3a ev a ->memory t a=memory s a.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)E Flow)as(u & SetData & Push).
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu & Vu).
pose proof(YP _ _ _ _ SetData M)as Mu.
intros a W;rewrite <-(YkMX s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData a W).
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YWd 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YWd 1],u)=(r,t))in Push];
eapply(YfQk u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End Qcas.

Module QbGL.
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
Import QGw Qbrp Qas QY Qyl QT7 Q6d QBk QuS Qap QahF Qm4 Qbr QQ QUq QwA QgR Qqk QR5 Qamb QaG QN QBl Qad QRe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Records.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first.

Definition record_room(s:state 64 F):Prop:=exists hp,Yo s hp /\w2n hp<=scratchStart /\
w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp.

End Records.

Section Low.
Context {F:Type}(tx msg:word 64).
Lemma YbJQ(s t:state 64 F):
record_room tx msg s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Yfe s t tx msg /\record_room tx msg t.
Proof.
intros(hp & H & Max & Msg & Tx)D B K W.
assert(P:Yo t hp)by(unfold Yo;rewrite K;exact H).
split;[|exists hp;auto].
refine(YaYT s t tx msg hp hp H P(N.le_refl _)D B _).
intros p I;apply W.
exact(N.le_trans _ _ _(Ybxf s tx msg hp H ltac:(lia)ltac:(lia)p I)Max).
Qed.

End Low.

Section Result.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first.

Lemma YbRx(s:state 64 F):Tables s ->record_room tx msg s.
Proof.
intros(hp & o & f & w & H & _ & Max & _ & T & Fm & L & A & _).
exists hp;split;[exact H|split;[exact Max|split;lia]].
Qed.

Lemma YkMU(s t:state 64 F)ev rec:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
Yfe s t tx msg.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj2 Ix)))as(h & o & f & w & H & _ & Max & _ & T & Fm & L & A & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
refine(YaYT s t tx msg hp top Ptr Hst(proj1 Span)D B _).
intros a WordAt.
pose proof(Ybxf s tx msg hp Ptr ltac:(lia)ltac:(lia)a WordAt)as Bound.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.

Theorem YgUV(s t:state 64 F)p ev rec r:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yfe s t tx msg /\record_room tx msg t.
Proof.
intros Q M Fr Ix Zero Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
pose proof(YkMU s u ev rec M Fr Ix Zero SetData)as GU.
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
destruct(YbJQ tx msg u t(YbRx u(proj1(proj1(proj2 Iu))))D B ltac:(apply Keys;cbn;tauto)Low)as(K & R).
exact(conj(Ygn s u t tx msg GU K)R).
Qed.
End Result.
End QbGL.

Module Qcat.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QGw Qbrp QabO Qas QgW Qcj QT Qa2 QU Qm5 QZ Qap Qm4 QQd QdL QQ Qbf9 QP2 QxN QaH Q9B QbW QakC QaG QN Qaq Qay QaO QbaU Q8r QaxV QKb Qad Qbm QaT.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.

 
Lemma YeiJ {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
YFq s bs tx msg fence first hp old fresh warm owns ->
forall p,record_word s tx msg p ->YhQ bs tx msg(old++fresh)p.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
p[->|(spec & Kind & [->|(h & r & b & len & Ptr & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YA;destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Ya6 s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;auto.
Qed.

Lemma YkTC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage ret:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Yfe s t tx msg.
Proof.
intros M Ch Fr Access Links Tables Run.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)s)as(k & Debit).
destruct(YagV s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_ & _ & _ & _ & hp & o & f & Initial & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Ptr:Yo t hp).
{ assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
unfold Yo;rewrite Keys;exact(proj1 Initial). }
refine(YaYT s t tx msg hp hp(proj1 Initial)Ptr(N.le_refl _)D B _).
intros p W;apply Cold;exact(YeiJ s bs tx msg fence first hp o f _ O Initial p W).
Qed.

Theorem Yheh {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
(forall hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YaiM bs tx msg((old++fresh)++warm)parent fence in
Yiy s parent P /\Yuh s P) ->
evaluate(Yc0,s)=(None,t) ->
Yfe s t tx msg.
Proof.
intros builder M Fr Gap Ch(Stack & Handles)Sites E.
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(YabK s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(YbRa s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YaiM bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(YbvM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(YbzN s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
refine(YaYT s t tx msg hp top Ptr P(proj1 Span)D B _).
intros p W;apply All;left;left;left.
pose proof(YeiJ s bs tx msg fence first hp old fresh warm
(YR bs pl rows n bo arr tx log builder fence first)Layout p W)as Cell.
destruct Cell as[X|[X|[X|(r & b & len & I & Seg & C)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End Qcat.

Module QcZ4.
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
Import QaEI Qcas QGw QbGL Qcat Qas QgW Qcj QFK QY QT Qyl QWy QU QsA QBk QZ Qap QaE QbQ Qm4 Qpb QQ QgR Qqk QaH QUA QaG QN Qay QV2 Qcd QRe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Lemma YkTd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfe s t tx msg.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
refine(Ygn s en(set_locals(locals s)last)tx msg(Ygl s en tx msg eq_refl)_).
refine(Ygn en last(set_locals(locals s)last)tx msg _(Ygl last(set_locals(locals s)last)tx msg eq_refl)).
exact(YkTC en last bs pl rows n bo arr tx log builder msg fence first child bound account storage ret M Name Fr
(Yh5 s en bound child account storage eq_refl Access)Links(YPP s en _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl)Body).
Qed.

Theorem YfXa {F}(s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yfe u t tx msg /\record_room tx msg t /\
(forall p,Y3a parent p ->memory t p=memory u p).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Run Flow.
assert(Valid:YxA u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YP _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YkTd u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru(Ym7 s u child msg Mem Links)Roll(proj1(proj1(proj2 Active))))as Ka.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
assert(Kc:Yfe a c tx msg).
{ refine(proj1(YbJQ tx msg a c
(YbRx bs pl rows n bo arr tx log builder msg fence first a(proj1(proj1(proj2 Ia))))D B
(Y5v a c None _(proj1 Ma)Account)_)).
intros p L;apply(YKC a c parent None(proj1 Ma)Act Account).
intros i I;apply Ypy;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct(YgUV bs pl rows n bo arr tx log builder msg fence first
c t Yy8 parent previous r(or_introl eq_refl)Mc Fr Ic FC End Flow)as(Kt & Room).
refine(conj(Ygn u a t tx msg Ka(Ygn a c t tx msg Kc Kt))(conj Room _)).
intros p Watch;destruct(Ydez parent p Fr Watch)as(Above & Off).
rewrite(YdGL c t Yy8 parent previous r bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC End Flow p Watch).
rewrite(YKC a c parent None(proj1 Ma)Act Account p).
- rewrite High;[now rewrite Mem|pose proof(proj1 Fr);lia].
- intros i I;apply Off;unfold accounting_slots in I;cbn in I;lia.
Qed.
End QcZ4.

Module QcHj.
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




Import QaEI Qcas QGw QbGL Qa5v Qyl Qah Qa2 QU Qce Qow QuS Qm5 QZ Qap QbV Qbw QaE QJ8 QQ QwA Qqk QJ QN QyE QQ9 QbU QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Context {F:Type}(base:state 64 F)(tx msg parent:word 64).
Let Good:=fun s=>Yfe base s tx msg /\record_room tx msg s /\
(forall p,Y3a parent p ->memory s p=memory base p).

Lemma YgPq(s t:state 64 F):
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall p,w2n p+8<=scratchStart ->memory t p=memory s p) ->
(forall p,Y3a parent p ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High(Known & Room & Old).
destruct(YbJQ tx msg s t Room D B(K _(or_intror(or_introl eq_refl)))W)as(Step & New).
refine(conj(Ygn base s t tx msg Known Step)(conj New _)).
intros p Wp;rewrite(High p Wp);exact(Old p Wp).
Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkAh(s t:state 64 F):
YG parent ->mapped s ->(w2n parent)+32<dimword 64 ->Ywl s scratchStart(w2n parent) ->
evaluate(YrJ,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(Yao7 s t scratchStart(w2n parent)(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YgPq;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W;apply K;right;exact(proj1(Ydez parent p Fr W)).
Qed.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeX5(s t:state 64 F)r:
mapped s ->YG parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(YiF,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

eapply YgPq;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p[->|Hi];apply HK;[rewrite Off by lia;lia|lia].
Qed.
Lemma YkAf root(start s t:state 64 F)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart(w2n parent))) ->
evaluate(YiG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->Ywl u scratchStart(w2n parent))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yji u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YkE u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(YkAh u t Fr
(YP _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.


Theorem YkAi root(start s t:state 64 F)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG parent ->YD s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart(w2n parent))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YkAf root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YeX5 u t _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.



End Dispatch.
End QcHj.

Module QcZ5.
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
Import QaEI QcHi Qcas Qce QaE QGw QcZ4 Qcil Qtj QaXU QcHj QbGL Qcat QabO Q9E QbM Qas QY QT Qyl QBk Qcz QuS Qm5 Qf7 QbQ Qm4 QQ QKc QalU QOg QwA QTV Qni QeX QN QdO Qet Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjGy {F}(head s t:state 64 F)result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Y7i bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
Yfe s t tx msg /\
(forall p,YD t p ->forall a,Y3a p a ->memory t a=memory s a).
Proof.
intros builder G M Gs Pl Bo(Joint & child & rec & parent & previous & kind & message & Stack & Link & Kind &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog)Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ku:Yfe s u tx msg).
{ pose proof(YbRx bs pl rows n bo arr tx log builder msg fence first s(proj1(proj1(proj1 Joint))))as Room.
refine(proj1(YbJQ tx msg s u Room Dom Byte _ _)).
- apply Keys;unfold Yie,Ylu;cbn;tauto.
- intros;now rewrite Mem. }
assert(Post:Yfe s last tx msg /\record_room tx msg last /\
(forall p,Y3a parent p ->memory last p=memory s p)).
2:{ destruct Post as(K & _ & Hi).
split;[exact(Ygn s last t tx msg K(Ygl last t tx msg(eq_sym End)))|].
intros q A a W;unfold YD in A.
rewrite <-(f_equal globals End:globals last=globals t),(proj1(YaNS u last _(proj1 Mu)Dispatch)),Ev in A;injection A as <-.
rewrite <-(f_equal(@memory _ _)End:memory last=memory t);exact(Hi a W). }
refine(YkAi s tx msg parent finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)_ Flow Dispatch).
intros p v o Which Site Arm Ok.
split.
2:{ intro Eq;subst o;exact(Ydje head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(YfXa s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero View Arm Ok)as(Kv & Rv & Hv).
refine(conj(Ygn s u v tx msg Ku Kv)(conj Rv _)).
intros a W;now rewrite(Hv a W),Mem.
- unfold YkE in Arm.
destruct(YoZ Yc0 YtA _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
pose proof(Yheh u c child parent previous bs pl rows n bo arr tx log buf msg fence first Mu Fr Above Ch Iu Sites Succ)as Kc.
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yzi;cbn;tauto);exact Zero).
destruct(YgUV bs pl rows n bo arr tx log builder msg fence first
c v YtA parent previous o(or_intror eq_refl) (YP _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok)as(Kv & Rv).
refine(conj(Ygn s u v tx msg Ku(Ygn u c v tx msg Kc Kv))(conj Rv _)).
intros a W.
rewrite(YdGL c v YtA parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) (YP _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok a W).
rewrite(Yfb4 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ a W).
now rewrite Mem.
Qed.
End QcZ5.

Module QcHk.
Import QTz Qa4l Qaf6 QalU Qce QaE.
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
Import QGw QalQ QasL Qr2 QcZ5 Qazo Qpx Qtj QaXU Qa8r Qb9 Qpa QciM Quw Qbwn QdA Qas QY Qh8 Qcz Qoc Qa1 QaN QaD Qpb QQ Qab QJ Qac QaR QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
 





End Pop.
End QcHk.

Module Qave.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QTz Qaf6 Qa4l QcHk Quw Qkv Quj Qcj Qac Qcc Qbh QY Qji Qlg Qcy QbE Qa1 Qa5 Qbj QaE.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Fixpoint saved_pairs(rec:word 64)(tail:list(word 64*word 64)):list(word 64*word 64):=
match tail with
| []=>[]
| (p,r)::rest=>(rec,p)::saved_pairs r rest
end.

Definition YwV(s:S)rec p:Prop:=
exists ev top tail,YaK s ev top tail /\List.In(rec,p)(saved_pairs top tail).

Section Saved.
Context(bs tx msg fence first:word 64).
Definition Yok(s:S):Prop:=
forall rec p,YwV s rec p ->
Ybic s bs tx msg fence first p rec /\Yxz s p msg bs.

Lemma YdVS head n:Yys 1 head=Some n ->
Yok(dec_clock(YcY head)).
Proof.
intros Meter rec p(ev & top & tail & (A & B & Ch) & Edge).
destruct(YaRO head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(Ylb _ e r _ Ch _(spill_root(dec_clock(YcY head))e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.

Lemma YH0 s t:Yl t=Yl s ->Yok s ->Yok t.
Proof.
intros Frame Keep rec p(ev & top & tail & Chain & Edge).
destruct Chain as(A & B & Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:YaK s ev top tail)by exact(conj A(conj B(Yim t s _ _ _(eq_sym M)Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L & Out & Res) & Target).
split.
- split;[exact(Ym7 s t p msg M L)|split;[now rewrite M|exact(Ysf s t _ _ _ _ _ _ Frame Res)]].
- unfold Yxz,Yj;rewrite M;exact Target.
Qed.

Definition Yg0M(head:S) (Filter:S->S->Prop)cut(C G:S->Prop):Prop:=
exists x y rec p,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
Yu1(dec_clock x)msg bs /\YfO(dec_clock x)tx /\
Yok(dec_clock x) /\Filter(dec_clock x)y /\YwV y rec p /\
~(Ybic y bs tx msg fence first p rec /\Yxz y p msg bs).

Lemma YkY2 y:~Yok(dec_clock y) ->
exists rec p,YwV y rec p /\
~(Ybic y bs tx msg fence first p rec /\Yxz y p msg bs).
Proof.
intros Bad;apply NNPP;intro None;apply Bad;apply(YH0 y(dec_clock y)eq_refl).
intros rec p E;apply NNPP;intro Lost;apply None;now exists rec,p.
Qed.



End Saved.
End Qave.

Module Qa5w.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qave QTz Qaf6 QGm Qb9 Qcj QY QaL Qvk Qf7 QbS Qap QZ Qma QbA Qcc Qbh QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yatz root stack ev top tail rec p:
nested_frames root stack((ev,top)::tail) ->List.In(rec,p)(saved_pairs top tail) ->
exists prev,List.In(p,prev)tail /\w2n prev+104<=w2n p /\w2n rec+104<=w2n p /\
(rec=top \/w2n ev+280<=w2n rec).
Proof.
revert ev top stack;induction tail as[|(q,r)rest IH];intros ev top stack Nest Edge;[contradiction|].
inversion Nest as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Edge as[E|More].
- injection E as <- <-;exists r;split;[now left|].
inversion Sub;subst. all:split;[assumption|split;[lia|now left]].
- destruct(IH q r stack0 Sub More)as(prev & InP & Fit & Bound & Pos).
destruct(YaJ _ _ _ Sub)as((_ & Floor & _) & _).
exists prev;split;[now right|];split;[exact Fit|split;[exact Bound|right;destruct Pos;subst;lia]].
Qed.

 
Lemma YeP4(s t:S)ev p prev bs tx msg fence first:
YoX s t ev ->YG p ->w2n ev+280<=w2n prev ->
Ycp s p prev ->Yb1 s t bs tx msg fence first ->
Yjs s bs tx msg fence first p ->Yjs t bs tx msg fence first p.
Proof.
intros Hi(_ & Roof & _)Gap(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)Pres R.
specialize(Above l L);change(w2n p+280<=2965299200)in Roof.
assert(High:forall b i,w2n prev<=w2n b ->w2n b+i<=w2n p+280 ->Yj t b i=Yj s b i).
{ intros b i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros l' a c Slot Ptr Cap Small Low.
rewrite(High p 88 ltac:(lia)ltac:(lia)),L in Slot;injection Slot as <-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Ptr;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
destruct(R l a c L Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Theorem Yg0G(s t:S)ev top tail root stack bs tx msg fence first:
YaK s ev top tail ->YaK t ev top tail ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
YoX s t ev ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
Yok bs tx msg fence first s ->Yok bs tx msg fence first t.
Proof.
intros Cs(At & Bt & Ct)N Full Hi Pres Msg Output Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(Ylb t ev top _ Ct _ Ch)as Eq;injection Eq as <-.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links & Out & R) & pm & addr & Slot & Field & Key & Place).
destruct(Yatz root stack ev top tail rec p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yj t p i=Yj s p i).
{ intros i Small;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ unfold Ybf,Y8 in Links |- *;unfold Yj in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+ split;[|exact(YeP4 s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a[(i & Off & ->)|(i & Off & ->)];apply Hi;
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Qa5w.

Module QbX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbyS QBE QoH QbJl QPC QHo.
Import Qaaw QFU QbSD QbSE Qdi Qca Qx9 Qr9.
Lemma YheE {F}(s t:state 64 F)ev rec parent item sp r:
mapped s ->YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
YJB s ev rec parent ->evaluate(swap_call,s)=(r,t) ->YaU r ->
YJB t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
exact(YheF en u ev rec parent(n2w 0)item sp _ M Fr Fp Gap Above eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YlrD {F}(s t:state 64 F)ev rec parent item r:
mapped s ->YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->
YJB s ev rec parent ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
YJB t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(YbRf _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Flow).
- pose proof(YbRf _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Logic.I)as Lx.
pose proof(YP _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yhv _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;exact Lx.
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(YheE x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Flow).
* pose proof(YheE x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Logic.I)as Lu.
exact(YbRf swap_end u t ev rec parent 1 r eq_refl(YP _ _ _ _ Swap Mx)Fr Fp Gap Above(proj1 Lu)(proj1(proj2 Lu))(proj2(proj2 Lu))Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem YlrE {F} b(s t:state 64 F)ev rec parent r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
YJB s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YJB t ev rec parent.
Proof.
intros Range O M Fr Fp Gap Above Live Run Good;pose proof(Ycck b Range)as L.
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(YayQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YayQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Yccm b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YcC5 b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(YlrD en u ev rec parent _ result M Fr Fp Gap Above A Live Body G)as Lu.
exact(Ybzs u t ev rec parent End Lu).
Qed.

Lemma YheB {F}(s t:state 64 F)ev rec parent b:
eval s Yan=Some(ValWord b) ->mapped s ->YG ev ->YG parent ->
w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
(forall z r,evaluate(dispatcher,YaY s b)=(r,z) ->Yaf r ->YJB z ev rec parent) ->
evaluate(Yz,s)=(None,t) ->YJB t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Transfer Call;set(en:=YaY s b)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t b k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(Ybzs u t ev rec parent(f_equal(@Yx _)End)).
exact(Yfcj entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End QbX0.

Module Qa60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QBL QyP QaK Qap Qsg Qbr QQ Qbp Qj6 QN Qaaw QFU QbX0 QbSD.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.

Lemma YkZt {F}(s t:state 64 F)ev rec parent left_arg right_arg i j sp r:
YG parent ->w2n ev+280<=w2n parent ->w2n rec+104<=w2n ev ->mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YJB s ev rec parent ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
YJB t ev rec parent.
Proof.
intros Fp Above Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
exact(YheF en u ev rec parent i j sp v M Fr Fp Gap Above eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.


Theorem Yg0H {F} exchange(s t:state 64 F)ev rec parent:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->YG ev ->
YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
YJB s ev rec parent ->evaluate(Yz,s)=(None,t) ->
YJB t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Live Call.
refine(YheB s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
set(en:=YaY s(n2w(YJL exchange))).
intros z r Run Good;destruct(YaVl exchange)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>YJB x ev rec parent)r Route Look eq_refl M
(fun x y=>Ybzs x y ev rec parent));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
destruct exchange;
[refine(YcZB ev rec(fun x=>YJB x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)|
refine(YcZC ev rec(fun x=>YJB x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)];
first[exact(fun x(w:YJB x ev rec parent)=>proj1 w)
|exact(fun x y=>Ybzs x y ev rec parent)
|exact(fun x y a b i j sp r=>YkZt x y ev rec parent a b i j sp r Fp Above Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx(St & Bk & Out)E Fw;
exact(YbRf stmt x y ev rec parent fuel rr Checked Mx Fx Fp Gap Above St Bk Out E Fw).
Qed.

Import Qae Qjf QbSE Qaaw QBL Qr9.
Theorem Ye4d {F}(s t:state 64 F)ev rec parent hp b:
Ypr b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->YG parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
YJB s ev rec parent ->evaluate(Yz,s)=(None,t) ->
YJB t ev rec parent.
Proof.
intros Check Fetch M Fr Fp Low Gap Above Hp Max Live Call.
apply Bool.orb_true_iff in Check as[Ext|Sw].
- apply Bool.orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(Yg0H false s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
+ exact(Yg0H true s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
- apply Bool.orb_true_iff in Sw as[Range|Test].
+ apply Bool.andb_true_iff in Range as(A & B);apply N.leb_le in A,B.
refine(YheB s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
intros z r E G;exact(YlrE b(YaY s(n2w b))z ev rec parent r
(conj A B)eq_refl M Fr Fp Gap Above Live E G).
+ exact(Ylrt s t ev rec parent hp b Test Fetch M Fr Fp Low Gap Above Hp Max Live Call).
Qed.
End Qa60.

Module QbwK.
Import Qaz.
Import Qdi.
Import QaD QbS QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaE QaQ QJ Qaa Qbj Qa1 Qcy Qay QaH Qa5 Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab Qca Qa1 Qag.
Import Parameters.
Import SourceSemantics.

Import Qadj QaR QmP QpP QcO QaK QZ Qb8 Qfq Qcf Qap QaA QY Qad Qae.

Import Qave Qa5w Qa60 Qaaw QbjJ QbGE Qb9 Qpx Qia Qjf QDb Qr9 QbX0 Qcc Qma Qdi Qak Qaw Qzr Qbh Qai QnQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkZp(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Y7 s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
Yok bs tx msg fence first s ->
YabV s t k \/Yok bs tx msg fence first t.
Proof.
intros M(((B & X) & _) & (P & Rt & Prefix & _) & _)Arena Run Work Saved.
destruct(classic(YabV s t k))as[Bad|Clean];[now left|right].
pose proof B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Ybv1 s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)].
{ exact(False_rect _(Clean Other)). }
destruct(YTB start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & _).
destruct(Ynt s t k(proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[exfalso;apply Clean;now left|].
pose proof(proj1 Next)as(Et & Ct & _).
pose proof Rt as(h & _ & _ & _ & H & A & Max & _ & _ & _ & Msg & Bound & _).
destruct(Ypr(w2n b))eqn:Cb.
2:{ exfalso;apply Clean;right;exists pc,b;auto. }
set(en:=Ybj(Ya2 s)pc)in *.
destruct(YEK en u ev rec h b(or_introl(YaTp b Cb))Fetch M Fr
(Ycz s ev rec Live)Gap(proj1 Live)H Max Call)as(_ & Keys & Low).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory u);exact(Low a Small). }
refine(Yg0G s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))(conj Et(conj Ct Sp))Nest Full _ _ _ _ Saved).
- pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a High;apply Keep;split;[right;exact High|].
intro Eq;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(YaFq s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _));
[rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Old a Small).
- intros i I;unfold Yj;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros p Edge Out.
destruct(Yatz root stack ev rec tail rec p Nest Edge)as(prev & I & Fit & _).
destruct(Ylf _ _ _ _ _ Nest p prev I)as(Above & Fp).
pose proof(Ye4d en u ev rec p h(w2n b)Cb Fetch M Fr Fp
(Ycz s ev rec Live)Gap ltac:(lia)H Max
(conj(proj1 Live)(conj(proj1(proj2 Live))Out))Call)as Su.
exact(proj2(proj2(Ybzs u t ev rec p(f_equal(@Yx _)End)Su))).
Qed.
End QbwK.

Module QanK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QLW Qpx Qb9 Qave Qa5w QY Qel Qgw Qia Qjf Qfq QaK QZ Qap Qf7 Qcc QaE QaL QQ QbS Qbp QcO Qcf Qni QmP QN Q8x Qkf Qjp QnQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

 
Lemma Yayh(s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YxP s tail ->
Ya0 t ev rec ->YdV s t ev rec ->
Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
Yok bs tx msg fence first s ->Yok bs tx msg fence first t.
Proof.
intros C N Full(Et & Ct & _)Obs Pres Msg Words Saved.
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yg0G s t ev rec tail root stack bs tx msg fence first C
(conj Et(conj Ct Sp))N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(Yatz root stack ev rec tail rec p N Edge)as(prev & I & Fit & _).
destruct(Ylf _ _ _ _ _ N p prev I)as(Above & _ & Top & _).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a[(i & Off & ->)|(i & Off & ->)].
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+ apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Words;cbn in Off;lia.
Qed.

Lemma Yzf ev rec i:
YG ev ->w2n rec+104<=w2n ev ->(i=72 \/i=80) ->
YKO ev(rec+n2w i)%w /\Yen ev rec(rec+n2w i)%w.
Proof.
intros(_ & Roof & _)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(R:forall j,j<=80 ->w2n(rec+n2w j)%w=w2n rec+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite R,E in Eq by lia;lia.
- rewrite R by lia;lia.
- intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite R,E in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !R in Eq by lia;lia.
Qed.

Lemma YkZJ(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
(YtJ s op \/Ytl s op) ->
eval s Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,s)=(None,t) ->
Yok bs tx msg fence first s ->Yok bs tx msg fence first t.
Proof.
intros M(((B & X) & _) & (P & Rt & Prefix & _) & _)Short Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec Live)as Low.
assert(Bank:Ydo s t ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(YaqZ s t ev rec op E Fetch M Fr Gap Live Run).
- unfold YD in Active;rewrite Ev in Active;injection Active as <-.
exact(YatK s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(YbYd s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(YcaU s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys & W).
refine(Yayh s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros owns R;exact(Yiz s t bs tx msg fence first owns R D Byte Keys W).
- destruct Rt as(h & _ & _ & _ & _ & _ & Max & _ & _ & _ & Msg & Bound & _).
change(w2n h<=scratchStart)in Max.
intros i I;unfold Yj;apply W;assert(i<=160)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(Yzf ev rec i Fr Gap I)as(A & B).
exact(proj2(YaKY s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)_ A B).
Qed.

Import Qa1 Qdi Qca Qak Qac QJ Qay Qbj Qaw QaH QbwK Qazo QdA QaWV QPf Qor.
Definition Yqy(s t:S)k(R:S->word 8->Prop):Prop:=
YbM s t k \/exists pc(op:word 8)u,let en:=Ybj(Ya2 s)pc in
eval s(Ya7(strlit "ev")0)=Some pc /\eval en Yan=Some(ValWord(w2w op)) /\
reached YU s Yz en /\evaluate(Yz,en)=(None,u) /\
Yl t=Yl u /\R en op.

Definition Yb97(en:S)(op:word 8):Prop:=
List.In(w2n op)Yabq /\~YtJ en op /\~Ytl en op.

Theorem YkYp(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->Y7 s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
Yok bs tx msg fence first s ->
~Yok bs tx msg fence first(dec_clock t) ->Yqy s t k Yb97.
Proof.
intros M Sep Bank Arena Run Work Saved Bad.
assert(Stop:~Yok bs tx msg fence first t)
by(intro Keep;exact(Bad(YH0 bs tx msg fence first t(dec_clock t)eq_refl Keep))).
destruct(classic(YbM s t k))as[Finish|Go];[now left|right].
destruct(YkZp start s t bs pl rows n bo arr tx log buf address msg fence first lo k
M Sep Arena Run Work Saved)as[[Clean|(pc & op & Pc & Fetch & Other)]|Keep];try contradiction.
destruct(Ynt s t k(proj1 M)Run Work)as[Finish|(q & u & byte & j & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(YlC _ _ _ _ k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End(conj(YbLp op Other)_)))))).
assert(Reject:~(YtJ en op \/Ytl en op)).
{ intro Early;apply Stop;apply(YH0 bs tx msg fence first u t End).
exact(YkZJ start en u bs pl rows n bo arr tx log buf address msg fence first lo op M
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
Early Fetch Call(YH0 bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E))).
Qed.
End QanK.

Module QaW0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QdA.
Import QzZ QcW QY Qgw Qia QZ Qcc QaE Qji QbS Qcy Qlg Qbh Qjp QnQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition YfKe(before:S):Prop:=
exists child rec parent prev message rest,
YaK before child rec((parent,prev)::rest) /\
Yiq before rec parent prev(n2w 2)message /\
Yj before child 112<>panSem.Word message.

 
Definition creation_pairs(s:S) (frames:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)frames ->Yj s r 16=panSem.Word(n2w 2) ->
Yj s p 112=Yj s r 40.

Definition YwM(s:S):Prop:=
forall ev rec tail,YaK s ev rec tail ->creation_pairs s((ev,rec)::tail).

Lemma YaGp s:YwM s ->~YfKe s.
Proof.
intros Keep(e & r & p & prev & m & tail & C & (_ & _ & Tag & Msg) & Bad).
apply Bad;exact(eq_trans(Keep e r _ C e r(or_introl eq_refl)Tag)Msg).
Qed.

Lemma YdpT head n:Yys 1 head=Some n ->
YwM(dec_clock(YcY head)).
Proof.
intros Meter ev top tail(A & B & Ch).
destruct(YaRO head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(Ylb _ e r _ Ch _(spill_root(dec_clock(YcY head))e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as <- <-.
change(Yj head r 16=panSem.Word(n2w 2))in T;rewrite Tag in T;discriminate.
Qed.

Lemma YfJE(s:S)ev rec tail:
YaK s ev rec tail ->creation_pairs s((ev,rec)::tail) ->YwM s.
Proof.
intros(A & B & Chain)Good e r fs(E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma YbKv root stack frames:
nested_frames root stack frames ->forall p r,List.In(p,r)frames ->w2n r+104<=w2n p.
Proof.
intro N;induction N;intros p r[Eq|I];try(injection Eq as <- <-;assumption).
- contradiction.
- exact(IHN p r I).
Qed.

Lemma YfKs(s t:S)ev rec tail root stack:
nested_frames root stack((ev,rec)::tail) ->
YdV s t ev rec ->Yj t ev 112=Yj s ev 112 ->
creation_pairs s((ev,rec)::tail) ->creation_pairs t((ev,rec)::tail).
Proof.
intros N Obs Msg Old.
pose proof(proj1(Ypi _ _ _ _ _ N))as Links.
intros p r I Tag.
assert(Keep:forall i,List.In i YaWI ->Yj t r i=Yj s r i)
by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag by(cbn;tauto);rewrite Keep by(cbn;tauto).
refine(eq_trans _(Old p r I Tag)).
destruct I as[Eq|InTail];[injection Eq as <- <-;exact Msg|].
destruct(Ylf _ _ _ _ _ N p r InTail)as(Above & _ & Roof & _).
pose proof(YbKv _ _ _ N p r(or_intror InTail)).
pose proof(YbKv _ _ _ N ev rec(or_introl eq_refl)).
change scratchEnd with 2965299200 in Roof.
unfold Yj;apply Obs;split.
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YaUp(s t:S)ev rec tail root stack:
spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV s t ev rec ->Yj t ev 112=Yj s ev 112 ->
creation_pairs s((ev,rec)::tail) ->YwM t.
Proof.
intros Chain N A R Obs Msg Old.
pose proof(proj1(Ypi _ _ _ _ _ N))as Links.
apply(YfJE t ev rec tail(conj A(conj R(Yo4 s t ev rec _ _ Chain Links Obs)))).
exact(YfKs s t ev rec tail root stack N Obs Msg Old).
Qed.

Lemma creation_pop(s t:S)child top parent prev tail root stack:
YaK s child top((parent,prev)::tail) ->
nested_frames root stack((parent,prev)::tail) ->
YD t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
YdV s t parent prev ->Yj t parent 112=Yj s parent 112 ->
YwM s ->YwM t.
Proof.
intros C N A R Obs Msg Old.
refine(YaUp s t parent prev tail root stack _ N A R Obs Msg _).
- destruct C as(_ & _ & Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub.
- intros p r I;exact(Old child top _ C p r(or_intror I)).
Qed.

 
Lemma YdpM(s t:S)ev rec tail root stack child top:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YaK t child top((ev,rec)::tail) ->
YdV s t ev rec ->Yj t ev 112=Yj s ev 112 ->
(Yj t top 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t top 40) ->
YwM s ->YwM t.
Proof.
intros C N Ct Obs Msg New Old.
apply(YfJE t child top _ Ct).
intros p r[Eq|I];[injection Eq as <- <-;exact New|].
exact(YfKs s t ev rec tail root stack N Obs Msg(Old ev rec tail C)p r I).
Qed.

Lemma Yiis(start s t:S)child top parent prev tail:
YbL start s ->YaK s child top((parent,prev)::tail) ->
YD t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
YdV s t parent prev ->Yj t parent 112=Yj s parent 112 ->
YwM s ->YwM t.
Proof.
intros(ev & r & fs & root & stack & Ex & N & Spill & _)Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(creation_pop s t child top parent prev tail root stack0 Chain Sub).
Qed.
End QaW0.

Module QbX1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QLW Qpx Qb9 Qave Qa5w QY Qel Qgw Qia Qjf Qfq QaK QZ Qap Qf7 Qcc QaE QaL QQ QbS Qbp QcO Qcf Qni QmP QN Q8x Qkf Qjp QnQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Import Qa1 Qdi Qca Qak Qac QJ Qay Qbj QaH QanK QbDe QbJ6 QctK QaW0 Qazo QdA QaWV QPf Qor.

Import Qbh Qkv.
Lemma creation_frame(s t:S):Yl t=Yl s ->YwM s ->YwM t.
Proof.
intros Frame Keep ev rec tail(A & B & Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
pose proof(Yim t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold creation_pairs,Yj;rewrite Mem;exact(Keep ev rec tail(conj A(conj B Sp))).
Qed.

Definition YfJM(s t:S):Prop:=
exists pc(op:word 8)u,let en:=Ybj(Ya2 s)pc in
eval s(Ya7(strlit "ev")0)=Some pc /\eval en Yan=Some(ValWord(w2w op)) /\
reached YU s Yz en /\evaluate(Yz,en)=(None,u) /\
Yl t=Yl u /\Yb97 en op.

Lemma Yifu(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YwM s ->~YwM(dec_clock t) ->
YbM s t k \/YfJM s t.
Proof.
intros M((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & (Own & Rt & _) & _)Run W Old Bad.
destruct(classic(YbM s t k))as[Finish|Go];[now left|right].
destruct(Ynt s t k(proj1 M)Run W)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=Ybj(Ya2 s)pc)in *.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec Live)as Low.
assert(Block:Ydo en u ev rec ->Yj u ev 112=Yj s ev 112 ->False).
{ intros(((A & R & _) & _) & Obs)Msg;apply Bad.
apply(creation_frame u(dec_clock t)End).
exact(YaUp s u ev rec tail root stack Spill Nest A R Obs Msg(Old ev rec tail(conj Ev(conj Cur Spill)))). }
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(YlC _ _ _ _ k pc(proj1 M)(reached_root _ _)Run W Go Pc)
(conj Call(conj End _))))).
split.
- destruct(Ypr(w2n op))eqn:Test;[exfalso|exact(YbLp op Test)].
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
apply(Block(YaVk en u ev rec hp(w2n op)Test Fetch M Fr Low Gap H Max Live Call)).
exact(proj1(proj2(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Test Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call))).
- enough(Reject:~(YtJ en op \/Ytl en op))
by(exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))).
intro Short;refine(Block _(proj1(proj2(Ye7S en u ev rec op Short Fetch M Fr Gap(proj1 Xs)Call)))).
destruct Short as[E|(other & Active & Test)].
+ exact(YaqZ en u ev rec op E Fetch M Fr Gap Live Call).
+ change(YD s other)in Active;unfold YD in Active;rewrite Ev in Active;injection Active as <-.
exact(YatK en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End QbX1.

Module Qa9G.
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

Import QGw QbX1 QaW0 Qaf6 Qb9 Qave QanK Qa4l Quw QY Qgw Qqa QZ Qf7 Qcc QaE QbS Qcf Qac Qbf QN Qaq QaO Qad Qng QeE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition YBf bs tx msg fence first(s:S):Prop:=
Yu1 s msg bs /\YfO s tx /\
Yok bs tx msg fence first s /\YwM s.

Lemma Yb2n bs tx msg fence first(s t:S):
Yl t=Yl s ->YBf bs tx msg fence first s ->YBf bs tx msg fence first t.
Proof.
intros Frame(Loc & Marks & Saved & Links).
refine(conj _(conj(proj2(Ygl s t tx msg Frame)Marks)
(conj(YH0 bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold YD in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
unfold Yxz,Yj;rewrite(f_equal(@memory _ _)Frame:memory t=memory s);exact(Loc ev Act).
Qed.

 
Lemma YeEy(s t:S)tx hp:
Yo t hp ->w2n tx+72<=w2n hp ->w2n hp<=scratchStart ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
YfO s tx ->YfO t tx.
Proof.
intros Hp Bound Hi Key Dom Be Words(A & B).
assert(Pass:forall spec,record_offset spec<=56 ->YfH s tx spec ->YfH t tx spec).
{ intros spec Small(h & r & H & Slot & Tr).
assert(He:Yo s hp)by(unfold Yo;rewrite <-Key;exact Hp).
pose proof(Yc7 s hp h He H)as Eq;subst h.
exists hp,r;split;[exact Hp|split].
- unfold Yj;rewrite Words;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- refine(Yed s t hp r Tr Dom Be _).
intros b len a Seg Cell;apply Words.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold YA in Cell;lia. }
split;[apply Pass;[cbn;lia|exact A]|apply Pass;[cbn;lia|exact B]].
Qed.

Lemma YcqU(s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YxP s tail ->
Ya0 t ev rec ->YdV s t ev rec ->
Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
Yj t ev 112=Yj s ev 112 ->(YfO s tx ->YfO t tx) ->
YBf bs tx msg fence first s ->YBf bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark(Loc & Marks & Saved & Links).
pose proof St as(A & B & _).
refine(conj _(conj(Mark Marks)(conj
(Yayh s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved)
(YaUp s t ev rec tail root stack(proj2(proj2 C))N A B Obs Slot(Links ev rec tail C))))).
intros e E;unfold YD in E,A;rewrite A in E;injection E as <-.
destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj K Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qa9G.

Module QaeS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLW Qel QhE QZ Qap Qb8 Qk5 QY.
Import Parameters.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjR(s:S)ev rec i:
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
(i=112) ->let a:=(ev+n2w i)%w in
Yls ev rec a /\Yen ev rec a /\YKO ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.
End QaeS.

Module Qaqy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma Qd6 Qpf Qgb QeL QY QT Qeq QAj QsG QZ Qap QbV QjE QoK Qbw QaE QaV Qbr QQ Qbp Qer QjF Q8F QdS QdX Qab QiY Qcf Qao QJ Qbv Qag Qjt QN QB3 QeN Qam.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YkZv {F}(s t:state 64 F)ev rec r:
mapped s ->YG ev ->YD s ev ->w2n rec+104<=w2n ev ->Yge s ev ->
YtW s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall off,off<=96 ->Yj t rec off=Yj s rec off.
Proof.
intros M Fr Ev Gap(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & cursor & B' & C' & T & Ceiling & Side)Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
rewrite Hptr in T;injection T as <-.
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yq;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo & Hi & Al);assert(Fr:YG ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YaTn ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
* unfold Ylg;destruct Side;[right|left];lia.
* apply Free;cbn;auto.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Definition saved_observation(ev rec a:word 64):=(exists off,off<=96 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma YkZn ev rec a:w2n rec+104<=w2n ev ->saved_observation ev rec a ->Yasi ev a.
Proof.
intros Gap[(off & L & ->)|Hi];[left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma YahD {F} stmt(s:state 64 F)ev rec a value:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->
forall site f args,YcE f=true ->YJ site f args ->
YcC stmt s(fun x=>YZn x ev rec /\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words & Old)Enter Body Good.
split;[exact(Ybri stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YSA;[exact(YkZn ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(YvH _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(YAI p en ev _ _ a(proj1 Mx)Ex(Yyb _ _ Globals)
(YvH _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(YgH p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QB3.YEh L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(YBw en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp rv Ex Read Body)as(_ & _ & K);exact(K a(Away 16 ltac:(lia))).
+ exact(f_equal(fun d=>fst d a)(YNo en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;destruct Watch as[(off & Small & ->)|High].
+ exact(YkZv en z ev rec o Mx Fr Ex Gap St Bank Width Body Good off Small).
+ exact(YgIr en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem Yb98 {F}stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
YZn s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
forall a,saved_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>YZn x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack & Bank & Record) & Old);split;[split;[exact(YhF x y ev rec Eq Stack)|split;[exact(Yal6 x y ev rec Eq Bank)|exact(ProofBatch0066.QAj.Ya85 x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(YtX stmt s P Transfer _(Yoq stmt s P Transfer YcE
(YahD stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End Qaqy.

Module QaXW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QaB QaeS Qbcd Qaqy QeL QFK QY QT Qa2 Qqs Qjf Qb8 QcK QZ Qap QaJ QaF QbV Qak Qbg QCD QWz Qaim Qbr QpV QQ Qer QgR Qqk Qab Qbq Qac Qag Qae0 Qov QN QBl Qk5 Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalRefund.
Context(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

 
Definition Yvh(s t:S):Prop:=
Ydo s t ev rec /\
Yj t ev 112=Yj s ev 112 /\
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) /\
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).

Lemma YvY s t u:Yvh s t ->Yvh t u ->Yvh s u.
Proof.
intros((_ & O) & A & B & D & E & G & L)((X & O') & A' & B' & D' & E' & G' & L').
exact(conj(conj X(fun a H=>eq_trans(O' a H)(O a H)))(conj(eq_trans A' A)
(conj(fun i H=>eq_trans(B' i H)(B i H))(conj(eq_trans D' D)(conj(eq_trans E' E)
(conj(fun k H=>eq_trans(G' k H)(G k H))(fun a H=>eq_trans(L' a H)(L a H)))))))).
Qed.

Lemma YIL s t:Yl t=Yl s ->Yaw s ev rec ->Yvh s t.
Proof.
intros F Live.
pose proof(f_equal(@memory _ _)F:memory t=memory s)as Mem.
refine(conj(YqN s s t ev rec(f_equal(@Yx _)F)(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj(f_equal memaddrs F)(conj(f_equal be F)(conj _ _)))))).
- unfold Yj;now rewrite Mem.
- unfold Yj;now rewrite Mem.
- now rewrite(f_equal globals F:globals t=globals s).
- now rewrite Mem.
Qed.

Lemma YaxV stmt s t fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
Yaw s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->Yvh s t.
Proof.
intros Check M Live Run Flow.
destruct(YjR s ev rec 112 Fr Gap Live eq_refl)as(Cls & _ & _ & _ & _ & Apart & _).
destruct(Ysx stmt s t ev rec fuel r Check M Fr(proj1 Live)Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(YLp s t s ev rec stmt fuel r Check M Fr Gap(conj Live(fun _ _=>eq_refl))Run Flow)
(conj(YatQ stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Cls Run Flow)
(conj _(conj D(conj B(conj _ W)))))).
- intros i I;refine(Yb98 stmt s t ev rec fuel r Check M Fr Gap Live Run Flow _ _).
left;exists i;split;[lia|reflexivity].
- intros k I;apply K;apply in_or_app;now right.
Qed.

Lemma YaQW(s t:S):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i Yjf ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
Yaw s ev rec ->Yvh s t.
Proof.
intros G D B Keep Live.
refine(conj(Yawz s t s ev rec Fr Gap G Keep(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj D(conj B(conj _ _)))))).
- unfold Yj;apply Keep;intros i I Eq;apply Ydg in Eq;
cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia.
- intros i I;unfold Yj;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
cbn[Yjf List.In]in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- now rewrite G.
- intros a H;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;lia|lia].
Qed.

Lemma Ya76(s t:S)dst val:
YuS Yjf dst val=true ->Yaw s ev rec ->evaluate(panLang.Store dst val,s)=(None,t) ->Yvh s t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ s ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YaQW s t(proj2(Ybi _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(YbE _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma Ycyq(s t:S):
mapped s ->Yaw s ev rec ->evaluate(Yo2,s)=(None,t) ->Yvh s t.
Proof.
intros M Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 3)(Yo2)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YaQW s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Free;apply Other;apply Free;cbn[Yjf List.In];auto 8.
Qed.


Lemma YeYo(s t:S)flag:
mapped s ->Yaw s ev rec ->YbNY s t ev flag ->Yvh s t.
Proof.
intros M Live(_ & x & last & cm & depth & Site & Run & End & G & K & _).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:Yvh s x).
{ apply(YaQW s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ Site)| |exact Live].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Yjf List.In]in *;tauto. }
rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & Final).
destruct(YaB Yo2 _ _ _ _ eq_refl Final)as(w & Cond & Push).
pose proof(Ya76 x u(Yfl(strlit "ev")64)(Op asm.Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl(proj1(proj1 Wx))A)as Wu.
pose proof(Ya76 u v(Yfl(strlit "ev")72)(Op asm.Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A Mx))as Mv.
pose proof(Ycyq v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YaxV YHU w last 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)
(proj1(proj1 Ww))Push Logic.I)as Wl.
exact(YvY _ _ _(YvY _ _ _(YvY _ _ _ Wx Wu)Wv)
(YvY _ _ _ Ww(YvY _ _ _ Wl(YIL last t End(proj1(proj1 Wl)))))).
Qed.

Lemma YeYp(en mid post fin y:S)flag value:
mapped en ->Yaw en ev rec ->YbNY en mid ev flag ->
Yl post=Yl mid ->mapped post ->
evaluate(QCD.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->Yvh en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(YeYo en mid flag M Live Depth)as A.
pose proof(YIL mid post Fp(proj1(proj1 A)))as B.
pose proof(YaxV _ post fin 1 _ started_tail_checked Mp(proj1(proj1 B))Tail Logic.I)as C.
exact(YvY _ _ _(YvY _ _ _ A B)(YvY _ _ _ C(YIL fin y Fy(proj1(proj1 C))))).
Qed.
End LocalRefund.
End QaXW.

Module QbzF.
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

Import QaXW Qa9G Qpx QanK QY Qah Qeq QeO Qel QfF Qgw QpG Qia Qfq QaK QZ QbF Qf7 Qcc QaE QQ QbS Qac Qni Qov QmP QN Qjp QhH Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




 
Lemma YggY(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV s t ev rec ->
Yj t ev 112=Yj s ev 112 ->
(forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
YBf bs tx msg fence first s ->YBf bs tx msg fence first t.
Proof.
intros(((B & Xs) & _) & (owns & Rt & _) & _)A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e & r & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
unfold YD in Ev,Et;rewrite Et in Ev;injection Ev as <-.
rewrite Ct in Cur;injection Cur as <-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l & X) & _).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct Rt as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaK s ev rec tail).
{ exact(conj A(conj C(Yo4 t s ev rec _ _ Spill
(proj1(Ypi _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:YxP s tail).
{ refine(Yd1D t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h & PH & Bound);exists h;rewrite <-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(YcqU s t ev rec tail root stack bs tx msg fence first Chain N Prev(proj1 Live)Obs _ _ Extra Ptr
(YeEy s t tx hp Hp ltac:(lia)Hi Key Dom Be Low)Old).
- intros region R;exact(Yiz s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.

 
Lemma YaMQ(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl t=Yl u ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
exists ev rec,YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
Yvh ev rec s t.
Proof.
intros M Z Err Call T Post.
pose proof Post as(((B & _) & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & (ew & Empty) & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(Ycz t ev rec Live)as Lo.
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact M).
destruct(Yg9 z u exn(proj1 Mz)Err Call)as(err & ls & last & v & _ & Arg & Body & End).
set(en:=set_locals ls(dec_clock z))in *.
assert(E:Yl en=Yl s)by exact Z.
assert(Fin:Yl t=Yl last)by exact(eq_trans T End).
pose proof(f_equal globals Fin:globals t=globals last)as FT.
pose proof(f_equal globals E:globals en=globals s)as FE.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty"] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Mz)_ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);rewrite <-FT;exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);now rewrite <-FT).
assert(Em:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);now rewrite <-FT).
destruct(YsT en last ev rec err v Mz Em A Fr C Lo Gap Arg Body)as(Keys & Words).
destruct(Ynl en last ev rec err v[]eq_refl Mz Em A C Fr Gap Arg Body)as(_ & Away).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs s)by(now rewrite(f_equal(@memaddrs _ _)Fin:memaddrs t=memaddrs last),D,(f_equal(@memaddrs _ _)E:memaddrs en=memaddrs s)).
assert(Be:be t=be s)by(now rewrite(f_equal(@be _ _)Fin:be t=be last),Byte,(f_equal(@be _ _)E:be en=be s)).
assert(Glob:forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite FT,<-FE;exact(Keys k I). }
assert(Low:forall a,w2n a<scratchStart ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Words. }
assert(High:forall a,Yen ev rec a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Away. }
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Obs:YdV s t ev rec).
{ intros a(Watch & Done);apply High;split;[|exact Done].
intros i I;apply YSA;[exact(Y8i ev rec a Gap Watch)| |].
- change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;lia. }
unfold YD in A;rewrite FE in A,C.
exists ev,rec;refine(conj A(conj C(conj(conj Live Obs)(conj _(conj _(conj Dom(conj Be(conj Glob _)))))))).
3:{ intros a B;apply Low;lia. }
2:{ intros i I;exact(High _(proj2(Yzf ev rec i Fr Gap I))). }
- unfold Yj;apply High;split.
+ intros i I Eq;apply Ydg in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yc4V(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yvh ev rec s t ->YBf bs tx msg fence first s ->YBf bs tx msg fence first t.
Proof.
intros Post A C((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(YggY start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.

Lemma YggX(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl t=Yl u ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo t ->
YBf bs tx msg fence first s ->YBf bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(YaMQ start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Call T Post)as(ev & rec & A & C & W).
exact(Yc4V start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
End QbzF.

Module QbTc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdP QY QU QTA QjR QkZ QN.
Open Scope N_scope.

Definition YbwL {F}(en:state 64 F)ev pm:Prop:=
exists sender recipient,Ya en(strlit "caller")sender /\Ya en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/Yj en pm 32=panSem.Word recipient).

Lemma Ykmy {F}(s:state 64 F)op ev pm vs p ls rt:
(op=244 \/op=250) ->Ya s(strlit "msg")pm ->
(op=250 ->Ya s(strlit "to")(ev+n2w 240)%w) ->
extra.OPT_MMAP(eval s)(fst(Yj9(YnY op)))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
YbwL(set_locals ls(dec_clock s))ev pm.
Proof.
intros Op PM To Eval L.
assert(Fourth:List.nth_error(fst(Yj9(YnY op)))4=Some
(if op=?244 then panLang.Load One(increment(strlit "msg")(n2w 32))else Var Local(strlit "to")))
by(destruct Op as[->| ->];reflexivity).
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold YbHr in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(QdP.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn[eval]in Value;rewrite(Ybc _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(Ya s(strlit "to")recipient)in Value.
unfold Ya in *;rewrite To in Value;now injection Value.
Qed.
End QbTc.

Module QcZ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE4 QY Q44 QT QU Qiu QZ Qap QaE Qgx QaM QQ QjR QQy Qbq Qrq QkZ QN QcZ Qhz Qy8 Qlu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YkmS {F} ev name tgt(u:state 64 F)n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path Yhe tgt u p s ->
mapped s ->YG ev ->YD s ev ->
(bound=true ->Ya s name(ev+n2w 240)%w) ->
exists z,caller_path Yhe tgt u tail z /\mapped z /\YD z ev /\
(forall a,YaaW ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>
destruct(Yrh f)as[cost|]eqn:Price;[|discriminate Cut];
assert(Off:Yhe(DecCall key sh f args q)=false)by
(cbn[Yhe];destruct(bool_decide(f=strlit "generic_call"))eqn:Bad;[|reflexivity];apply bool_decide_spec in Bad;rewrite Bad in Price;discriminate Price);
destruct(YaCW _ _ _ _ _ _ _ _ _ Off Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:Yw5 s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(YePh s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(Ya2o name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y(YbAf name bound key f)Cut Next(YP _ _ _ _ Run M)Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.

Definition YeU4 op:=match YnY op with Dec _ _ _ q=>q|p=>p end.

Lemma Ykn6 op:(op=244 \/op=250) ->
paid_chain 7(Yh(Yaz op))=Some(YnY op) /\
YnY op=Dec(strlit "msg")One(Yf3 112)(YeU4 op) /\
spine_keeps(strlit "msg")Yhe(YeU4 op)=true /\
(op=250 ->scanned_to(strlit "to")7(Yh(Yaz op))false=true /\
spine_keeps(strlit "to")Yhe(YeU4 op)=true).
Proof. intros[->| ->];vm_compute;repeat split;intros;try reflexivity;discriminate. Qed.

Lemma Ykny ev:YG ev ->YaaW ev(ev+n2w 112)%w.
Proof.
intros(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia.
- left;rewrite Yq by lia;lia.
Qed.

Lemma YknE {F}(h u:state 64 F)ev op tgt:
(op=244 \/op=250) ->mapped h ->YG ev ->YD h ev ->
caller_path Yhe tgt u(Yh(Yaz op))h ->
exists pm,Yj h ev 112=panSem.Word pm /\Ya u(strlit "msg")pm /\
(op=250 ->Ya u(strlit "to")(ev+n2w 240)%w).
Proof.
intros Op M Fr Ev Path.
destruct(Ykn6 op Op)as(Cut & Sh & KeepMsg & Scan).
destruct(YkmS ev(strlit "to")tgt u 7 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
rewrite Sh in Here.
destruct(YS3 _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(Ykny ev Fr);exact Ptr).
rewrite(YeC z ev 112 pm Ez(Yca z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as <-.
exists pm;split;[reflexivity|split].
- unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest KeepMsg);apply Ybt7.
- intro Static;destruct(Scan Static)as(Test & Kept).
unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest Kept).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Mask Test).
Qed.
End QcZ6.

Module QctN.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbTc QcZ6 Qci QG2 QjN QY QT QU Qap QaE QTA Qgx QCD QaM QQ QjR Qat Qab QaH QoB QJ Qac Qag QkZ Qa8 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.


Theorem YdmJ {F} op(p:prog 64)(s t:state 64 F)ret:
p=Yh(Yaz op) ->(op=244 \/op=250) ->fst(Yj9 p)=fst(Yj9(YnY op)) ->
prefix_target Yhe[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(YdN p,s)=(None,pre) /\Yx pre=Yx en /\
reached p s(Yh guestFn_generic_call)en /\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
(forall ev,YG ev ->YD s ev ->exists pm,Yj s ev 112=panSem.Word pm /\YbwL en ev pm) /\
YlW en /\ (flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
Yl post=Yl mid /\mapped post /\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Decl Kind Actual Cut M Run.
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
rewrite Actual in Args;pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[|split;[exact Q|split]]]]]].
- intros ev Fr Active.
rewrite Decl in Path.
destruct(YknE s site ev op _ Kind M Fr Active Path)as(pm & Slot & Key & To).
exists pm;split;[exact Slot|].
rewrite Actual in Args;rewrite(YlG _ _ _ _ Site),(proj1 M)in Look.
exact(Ykmy site op ev pm vs _ ls rt Kind Key To Args Look).
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
End QctN.

Module QciN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaXW Qcak QY Qkw Qqs Qv6 Qb8 QZ Qap Qak Qbg QWz Qaim QpV QQ QeV Qqk Qab QN Qj3 Qajf Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Raised.
Context(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

Lemma YkBB(s t:S)err:
mapped s ->Yaw s ev rec ->
evaluate(YOy,s)=(Some(Exception evm_tag err),t) ->Yvh ev rec s t.
Proof.
intros M Live Run;rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t err(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t err(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w & Cond & Push).
pose proof(Ya76 ev rec Fr Gap s u(Yfl(strlit "ev")64)(Op asm.Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Live A)as Wu.
pose proof(Ya76 ev rec Fr Gap u v(Yfl(strlit "ev")72)(Op asm.Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Ycyq ev rec Fr Gap v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YaxV ev rec Fr Gap YHU w t 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)
(proj1(proj1 Ww))Push eq_refl)as Wl.
exact(YvY ev rec _ _ _(YvY ev rec _ _ _ Wu Wv)(YvY ev rec _ _ _ Ww Wl)).
Qed.

Lemma Yc4Y(s t:S)err:
mapped s ->Y7 s ->Yaw s ev rec ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->Yvh ev rec s t.
Proof.
intros M Ga Live Run.
pose proof Live as((Ev & Cur & (empty & Empty) & _) & _).
destruct(Ybz9 s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Wu:Yvh ev rec s u).
{ apply(YaQW ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact Live].
intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Yjf List.In]in *;tauto. }
enough(W:Yvh ev rec u last).
{ exact(YvY ev rec _ _ _ Wu(YvY ev rec _ _ _ W(YIL ev rec last t End(proj1(proj1 W))))). }
destruct Cases as[->| ->];[exact(YkBB u last err Mu(proj1(proj1 Wu))Branch)|].
assert(Gu:Y7 u)by(unfold Y7,YaL in *;rewrite Gl;exact Ga).
pose proof(proj1(proj1 Wu))as Sx.
assert(Ar:child_arena u rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(YcDH u last rec err Mu Gu Ar Branch)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom & _ & Be & _).
refine(conj(YdDO u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch)
(conj _(conj _(conj Dom(conj Be(conj _ _)))))).
- unfold Yj;apply Words;right;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold Yj;apply Words;right;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros a H;apply Words;left;lia.
Qed.
End Raised.
End QciN.

Module Qb3z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QctN QbTc QciN Qaw QaK QZ QDM QaW0 QbzF Qa9G QaXW QaLQ Qpx Qaf6 Qbcd Qcj QY QT Qb8 Qap Qbg QaE Qgx QCD Q4k QaM QQ QjR Qbp Qab Qkv QoB QJ Qac Qag QkZ QN Qj3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition Ya7n bs tx msg fence first(s:S):Prop:=
YBf bs tx msg fence first s /\
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\Yaw s ev rec.

Lemma YeSy bs tx msg fence first(s t:S):
Yx s=Yx t ->memaddrs t=memaddrs s ->be t=be s ->
Ya7n bs tx msg fence first s ->Ya7n bs tx msg fence first t.
Proof.
intros Eq D B(Old & e & r & Fr & Gap & Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
destruct Old as(Loc & Marks & Saved & Links).
refine(conj _(conj(Y3O s t tx(eq_sym Eq)D B Marks)(conj _ _))).
+ intros ev A;unfold YD in A;rewrite Gl in A.
unfold Yxz,Yj;rewrite Mem;exact(Loc ev A).
+ intros rec p(ev & top & tail & (A & C & Ch) & Edge).
rewrite Gl in A,C.
pose proof(Yim t s _ _ _(eq_sym Mem)Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj(conj A(conj C Sp))Edge)))))as((L & Out & Res) & Target).
split;[|unfold Yxz,Yj;rewrite Mem;exact Target].
split;[exact(Ym7 s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold Yj;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above & owns & Rt & O).
exact(conj Above(ex_intro _ owns(conj(YSi s t _ _ _ _ _ _ Rt(eq_sym Eq)D B)O))).
+ intros ev top tail(A & C & Ch);rewrite Gl in A,C.
unfold creation_pairs,Yj;rewrite Mem.
exact(Links ev top tail(conj A(conj C(Yim t s _ _ _(eq_sym Mem)Ch)))).
- exists e,r;exact(conj Fr(conj Gap(Yei s t e r(eq_sym Eq)Stack))).
Qed.

 
Definition YgJQ bs tx msg fence first(h y:S)op:Prop:=
let body:=Yh(Yaz op)in
exists pre en mid flag,evaluate(YdN body,h)=(None,pre) /\
Yx pre=Yx en /\reached body h Ybm en /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\
(forall ev,YG ev ->YD h ev ->exists pm,Yj h ev 112=panSem.Word pm /\YbwL en ev pm) /\
YlW en /\
(~Ya7n bs tx msg fence first pre \/
(flag=ValWord(n2w 1) /\Yl y=Yl mid /\Ya7n bs tx msg fence first en /\
~YBf bs tx msg fence first mid)).

Lemma YknD(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) ->
Yl y=Yl t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~YBf bs tx msg fence first y ->YgJQ bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=Yh(Yaz op))in *.
assert(Args:fst(Yj9 body)=fst(Yj9(YnY op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YdmJ op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(Ya7n bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(YeSy bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(Yb2n bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(YaoH en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
destruct(YeYp ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))
as((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(YggY start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.

Definition YgKd bs tx msg fence first(h t:S)op exn:Prop:=
let body:=Yh(Yaz op)in
let err:=Some(Exception(strlit "EvmErr")exn)in
(evaluate(YdN body,h)=(err,t) /\~Ya7n bs tx msg fence first t) \/
exists pre en mid,evaluate(YdN body,h)=(None,pre) /\
Yx pre=Yx en /\reached body h Ybm en /\
YlW en /\evaluate(Ybm,en)=(err,mid) /\
Yl t=Yl mid /\~Ya7n bs tx msg fence first pre.

Lemma Ykov(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached(Yh(Yaz op))h Ybm en ->Y7 en) ->
Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl y=Yl u ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~YBf bs tx msg fence first y ->YgKd bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(YP _ _ _ _ Run M)as Mt.
set(body:=Yh(Yaz op))in *.
assert(Args:fst(Yj9 body)=fst(Yj9(YnY op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(Yacn op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].
- left;split;[exact Early|].
intros(Old & _);apply Bad.
exact(YggX start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(YeSy bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(Yc4Y ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YIL ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YaMQ start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & r & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold YD in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.
apply Bad;exact(Yc4V start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C(YvY ev rec _ _ _ W(YvY ev rec _ _ _ Wt Wy))Old).
Qed.
End Qb3z.

Module Qa4n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa8r QT QU QabB QaK Qa1 Qca Qak Qgx Qaof QQ Qbp QaH QcO QJ Qac QiU QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition Yxq(s y:S)(Q:N->S->S->option(result 64)->Prop):Prop:=
exists pc(b:word 8)h t r,let en:=Ybj(Ya2 s)pc in
let op:=w2n b in let body:=Yh(Yaz op)in
eval s(Ya7(strlit "ev")0)=Some pc /\
eval en Yan=Some(ValWord(w2w b)) /\ ~Yer en b /\
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) /\
reached YU s Yz en /\reached Yz en body h /\
Yl h=Yl s /\evaluate(body,h)=(r,t) /\Q op h t r /\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u) /\Yl y=Yl u)).

Lemma YeEe(x y:S):mapped x ->YSr x y ->Yxq x y(fun _ _ _ _=>True).
Proof.
intros M(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End).
set(s:=Ybj(Ya2 x)pc)in *.
set(op:=w2n b)in *.
change(mapped s)in M.
assert(K:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by tauto.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exists pc,b,h,t,(Some(panSem.Return v)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
left;exists v;split;[reflexivity|now rewrite End].
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
exists pc,b,h,t,(Some(Exception(strlit "EvmErr")exn)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.

Import Qa9G QbzF Qpx Qag.

Import Qb3z Qj3 Qaw Qaa.

Definition Ydyh bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=
let P:=YBf bs tx msg fence first in
P h /\~P t /\
((op=244 \/op=250) ->
(exists value,r=Some(panSem.Return value) /\YgJQ bs tx msg fence first h y op) \/
(exists exn,r=Some(Exception(strlit "EvmErr")exn) /\YgKd bs tx msg fence first h t op exn)).

Lemma YjpB(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->YSr x y ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YU x Ybm en ->Y7 en) ->
let P:=YBf bs tx msg fence first in
P x ->~P y ->Yxq x y(Ydyh bs tx msg fence first y).
Proof.
intros M Launch Post Arena P Good Bad.
destruct(YeEe x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(Yb2n bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- exact(Yb2n bs tx msg fence first t y Fin Ok).
- exact(YggX start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
(YP _ _ _ _ Hr Mh)Z Err Catch Fin Post Ok). }
split;[exact Lost|intro Op].
destruct Suffix as[(v & -> & Fin)|(exn & z & u & -> & Z & Err & Catch & Fin)].
- left;exists v;split;[reflexivity|].
exact(YknD start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr Fin Post Bad).
- right;exists exn;split;[reflexivity|].
exact(Ykov start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr
(fun en R=>Arena en(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Bad).
Qed.
End Qa4n.

Module Qduz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh1 Qxq QY QT QU Qap QaE QaM QQ QQy Qbq Qrq QN QeN QcZ Qhz Qy8 Qam Qlu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QaE4.
Fixpoint chain_clear(mark:prog 64->bool) (n:nat)(p:prog 64):bool:=
match n,p with
|O,_=>true
|S k,DecCall _ _ _ _ q=>negb(mark p)&&chain_clear mark k q
|_,_=>false end.

Lemma YjCS {F} mark ev name tgt(u:state 64 F)n:
forall p tail s bound,paid_chain n p=Some tail ->chain_clear mark n p=true ->caller_path mark tgt u p s ->
mapped s ->YG ev ->YD s ev ->
(bound=true ->Ya s name(ev+n2w 240)%w) ->
exists z,caller_path mark tgt u tail z /\mapped z /\YD z ev /\
(forall a,YaaW ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Clean Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
cbn[chain_clear]in Clean;apply andb_true_iff in Clean as[Off Clean];apply negb_true_iff in Off.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>
destruct(Yrh f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(YaCW _ _ _ _ _ _ _ _ _ Off Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:Yw5 s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(YePh s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(Ya2o name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y(YbAf name bound key f)Cut Clean Next(YP _ _ _ _ Run M)Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End Qduz.

Module Qb3A.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE4 Q8v Qxq QY Q44 QT QU Qiu QZ Qap QaE Qgx QaM QQ QjR Qbq QN QcZ Qhz Qy8.
Import Qduz QR9 QyJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.



Definition Yc8M op:=match YJN op with Dec _ _ _ q=>q|p=>p end.
Definition Yg34 op:=match Yc8M op with Dec _ _ _ q=>q|p=>p end.

Lemma sender_scan op:(op=241 \/op=242) ->
chain_clear sender_site 8(Yey op)=true /\
paid_chain 8(Yey op)=Some(YJN op) /\
scanned_to(Ygx op)8(Yey op)false=true /\
YJN op=Dec(strlit "msg")One(Yf3 112)(Yc8M op) /\
spine_keeps(strlit "msg")sender_site(Yc8M op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma Yk7h:
spine_keeps(strlit "to")sender_site(Yc8M 241)=true /\
Yc8M 242=Dec(strlit "to")One YRW(Yg34 242) /\
spine_keeps(strlit "to")sender_site(Yg34 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QbXO.
Definition Yk6m {F}(h u:state 64 F)ev(op:N):Prop:=
exists pm to,Yj h ev 112=panSem.Word pm /\Ya u(strlit "msg")pm /\
Ya u(strlit "to")to /\
(op=241 \/(YaaW ev(pm+n2w 32)%w ->Yj h pm 32=panSem.Word to)).

Theorem YdV5 {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
caller_path sender_site tgt u(Yey op)h ->
Yk6m h u ev op.
Proof.
intros Op M Fr Ev Path.
destruct(sender_scan op Op)as(Clean & Cut & Scan & Sh & KeepMsg).
destruct(YjCS sender_site ev(Ygx op)tgt u 8 _ _ h false Cut Clean Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YS3 _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(Ygpi ev Fr);exact Ptr).
rewrite(YeC z ev 112 pm Ez(Yca z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as <-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest KeepMsg);apply Ybt7).
destruct Yk7h as(KeepCall & Code & KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YS3 _ _ _ _ _ _ _ _ Rest eq_refl)as(rv & ReadTo & Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in *.
assert(Key:Ya x(strlit "msg")pm)by apply Ybt7.
unfold YRW in ReadTo;cbn[eval]in ReadTo;rewrite(Ybc _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as <-.
destruct(Yj z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+ unfold Ya;rewrite(YaiX _ _ _ _ _ _ Tail KeepCode),Ybt7.
change(Some(Val(Yj z pm 32))=Some(ValWord to));now rewrite At.
+ intro Safe;unfold Yj in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End Qb3A.

Module QKJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QPb Qaqy QWK QaAo Qxl QY QT Qnv Qel QcK QZ Qap QaF QbV QaE QbQ QhE Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Qao QJ Qbv Qag QbA Qj6 QkZ QN Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Definition record_words(b t:state 64 F) (ptr:word 64):Prop:=
forall i,i<=96 ->Yj t ptr i=Yj b ptr i.

Lemma Ybxe i:i<=96 ->w2n(rec+n2w i)%w+8<=w2n ev.
Proof. intros Small;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. Qed.

Lemma record_store(x z:state 64 F)dst val r:
YuS[72;184]dst val=true ->YD x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->YaU r ->record_words x z rec.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

intros j J;unfold Yj;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
intro Eq;pose proof(Ybxe j J)as L;rewrite Eq,Off in L by(cbn in In;lia);lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Lemma record_step(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
YcC(YdN(Yh f0))e Inv site f args) ->
Inv e ->evaluate(YdN(Yh f0),e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Kind M Writers Ie Run Flow.
assert(Check:Yj7 YqI(effect_function Yx1 5)(YdN(Yh f0))=true)
by(destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(Yzp _ e Inv T0 _(Yoq _ _ Inv T0 Yx1 _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcE f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YahD _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite <- (W i I);unfold Yj.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(Ybxe i I);lia. }
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YcaN o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).
+ exact(Writers site f args Wr Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix & W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YarP x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

End Prefix.
End QKJ.

Module Q6R.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Theorem YdmK(e y:state 64 F)stmt bnd extra special r:
Yj7 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Inv site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdX stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(Yzp _ e Inv T0 _(Yoq _ _ Inv T0 bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcE f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YahD _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite <- (W i I);unfold Yj.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(Ybxe ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YcaN o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).
+ exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(YqI q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix & W0);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YarP x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem YchZ(e y:state 64 F)stmt bnd extra special r:
Yj7 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Inv site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdX stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Check Class M Writers.
exact(YdmK e y stmt bnd extra special r Check Class M
(fun site f args _=>Writers site f args)).
Qed.

Theorem Ya68(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))e Inv site f args) ->
Inv e ->evaluate(before_mark YbU(Yh f0),e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YchZ e y _ Yakl extra YcA3 r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold Yakl in B;apply andb_true_iff in B as[B Ne].
unfold YRE,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix & W)En Body Flow.
split.
{ exact(Yby2 o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(YF7(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite <-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(Ybxe ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Q6R.

Module QLy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import Q6R QUu QahJ Q7p.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).


Definition Yide(second:bool)f :=
if second then YbWR f else YbWU f ||bool_decide(f=strlit "get_account").
Definition creation_writers(second:bool)f :=bool_decide(f=strlit "extend_memory") ||Yide second f.
Definition creation_prefix(second:bool):=
before_mark YiY(Yh(if second then guestFn_op_create2 else guestFn_op_create)).
Definition creation_boundary second f :=
(Yx1 f &&negb(Ydv YhZ f)) ||Yacu f ||creation_writers second f.






End Prefix.
End QLy.

Module Qbua.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXO QbS6 QaE4 Qxq QY QT QU QZ Qap QaE Qnl QaM QQ Qbp QN QdY Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qbt8 Qb3A QyJ QR9 Q8v Qao Qab Qadi QJ Qbv Qgx Q44.
Import extra.

Fixpoint binding_args(mark:prog 64->bool) (q:prog 64):option(list(exp 64)):=
if mark q then match q with DecCall _ _ _ args _=>Some args|_=>None end
else match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>binding_args mark b
|_=>None end.

Lemma Ycgy {F} mark site(x h:state 64 F)q:
caller_path mark site x q h ->binding_args mark q=binding_args mark site.
Proof.
intros Path;induction Path;[reflexivity|..];cbn[binding_args];rewrite H;assumption.
Qed.

Lemma Yg36 op(h x:S)ev bs site args p ls rt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\YcL bs addr.
Proof.
intros Op M Fr Ev At Site Here(vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key).
pose proof(binding_spine_path sender_site Yalh sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YdV5 h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site(Yey op)=Some args).
{ rewrite(Ycgy _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YRW]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold YRW in Av;cbn[eval]in Av;rewrite(Ybc _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qbua.

Module QaPg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXO QbS6 QaE4 Qxq QY QT QU QZ Qap QaE Qnl QaM QQ Qbp QN QdY Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qbt8 Qb3A QyJ QR9 Q8v Qao Qab Qadi QJ Qbv Qgx Q44.
Import extra.


Import QLy Qbua Qhz QbV Qact Qbi Qax Qag Qak Qbq.
Definition account_mark(q:prog 64):bool:=
match q with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition Yht1:=Eval vm_compute in grow_bad account_mark[]20.
Definition YbBA f:=negb(Ydv Yht1 f).
Example YVq:forallb(YaE account_mark YbBA)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Fixpoint preceding(q:prog 64):option(prog 64):=
if account_mark q then None else
match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>if account_mark b then Some q else preceding b
|_=>None end.

Definition account_site:=match preceding(creation_prefix false)with
|Some(Dec _ _ _ b)=>b|_=>panLang.Skip end.
Lemma Ydgn:
checked_binding_spine account_mark YbBA(creation_prefix false)=true /\
preceding(creation_prefix false)=Some(Dec(strlit "msg")One(Yf3 112)account_site) /\
account_mark account_site=true /\binding_args account_mark(creation_prefix false)=Some[YRW].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaPg.

Module QaJh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaPg QjN Qke Qbu QaM QQ Qbp QJ Qac Qj6 QN QbWQ QRJ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition Yg7M:=match Yby with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition size_guard:=If Yg7M(Raise(strlit "EvmErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition YhlU:=match before_mark account_mark Yby with Seq _ b=>b|_=>panLang.Skip end.
Definition sender_site:=match prefix_target account_mark[]Yby with Some q=>q|_=>panLang.Skip end.
Lemma Ye6a:prefix_target account_mark[]Yby=Some sender_site /\
before_mark account_mark Yby=Seq size_guard YhlU.
Proof. split;reflexivity. Qed.

Lemma Ylc5(s t:S)ex:
code s=Yi ->
evaluate(before_mark account_mark Yby,s)=(Some(Exception(strlit "EvmErr")ex),t) ->
Yl t=Yl s.
Proof.
intros C Run;rewrite(proj2 Ye6a),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(size_guard,s))as[[o|]u]eqn:Guard.
2:{ pose proof(YcTL _ _ _ _ _ Guard)as ->.
exact(False_rect _(Yzt _(@YmM HostMemory.HostMemory 8)
YhlU ltac:(vm_compute;reflexivity)s t ex C Run)). }
injection Run as -> ->.
unfold size_guard in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s Yg7M)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;try discriminate Guard.
destruct(FLOOKUP _ _)in Guard;try discriminate Guard.
cbn[eval]in Guard;destruct(andb _ _)in Guard;try discriminate Guard;injection Guard as <- <-;reflexivity.
Qed.

Definition Ye6g(en mid:S)r:Prop:=
exists x last,caller_path account_mark sender_site x Yby en /\
reached Yby en sender_site x /\evaluate(sender_site,x)=(r,last) /\Yl mid=Yl last.

Lemma YavE(en mid:S)r:
mapped en ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(Yby,en)=(r,mid) ->
(Yl mid=Yl en /\exists ex,r=Some(Exception(strlit "EvmErr")ex)) \/Ye6g en mid r.
Proof.
intros M Shape Run.
enough((exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark account_mark Yby,en)=(r,mid)) \/
exists x last,caller_path account_mark sender_site x Yby en /\
reached Yby en sender_site x /\evaluate(sender_site,x)=(r,last))
as[(ex & -> & Early)|(x & last & Path & Site & Bind)].
- left;split;[exact(Ylc5 _ _ _(proj1 M)Early)|now exists ex].
- right;exists x,last;destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit).
rewrite Run in Back;injection Back as <-;auto.
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(YgP _ _ _ _(proj1 Ye6a)_ _ _ _ _(reached_root _ en)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(YCt _ _ _(proj1 Ye6a)_ _ _ _ _ _(reached_root _ en)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End QaJh.

Module Qai0.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Definition YHC:=match Yyw with Seq _ q=>q|_=>panLang.Skip end.
Example create_success_structure:Yyw=Seq Yc0 YHC.
Proof. reflexivity. Qed.
End Qai0.

Module Qam0.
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
Import QT Qn9 QU Q1S QBk QaE Qa0 QQ Qac Qj6 QN Qai0 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition push_address:=discard "stack_push"[Var Local(strlit "av")].
Definition address_tail:=DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "address_to_u256")
[Var Local(strlit "contract_address")]push_address.
Lemma YhxW {F}(s t:state 64 F)r:
code s=Yi ->evaluate(address_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists x z,memory x=memory s /\globals x=globals s /\memaddrs x=memaddrs s /\be x=be s /\code x=code s /\evaluate(push_address,x)=(r,z) /\Yl t=Yl z.
Proof.
intros C E Flow;unfold address_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try solve[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;try solve[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|].
1-4,7-8:injection E as <- <-;destruct Flow as[Bad|[w Bad]];discriminate.
- destruct(_ && _)%bool in E;[|injection E as <- <-;destruct Flow as[Bad|[w Bad]];discriminate].
destruct(evaluate(push_address,_))as[o z]eqn:Z in E;injection E as <- <-.
destruct(YcG2 s u[Var Local(strlit "contract_address")]b ls rt v C ltac:(exists vs;auto)B)as(M & G).
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & By & _).
eexists;exists z;refine(conj _(conj _(conj _(conj _(conj _(conj Z eq_refl)))))).
all:first[exact M|exact G|exact D|exact By|exact(evaluate_code_invariant _ _ _ _ B)].
- injection E as <- <-;destruct Flow as[Bad|(w & Eq)];[discriminate|injection Eq as -> ->].
rewrite C in L;exfalso.
exact(YmM 6(strlit "address_to_u256")ltac:(vm_compute;reflexivity)vs b ls rt L(set_locals ls(dec_clock s))u w C B).
Qed.

Lemma YekW {F}(s t:state 64 F)ev empty:
code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybdp,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Ev Empty Run;rewrite creation_set_retdata_shape in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & out & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "empty"))as[ptr|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(Y48 entry z ev empty out)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.

Lemma YaGr {F}(s t:state 64 F)r ev empty:
code s=Yi ->YD s ev ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(YHC,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
mapped s ->exists x z,mapped x /\globals x=globals s /\memaddrs x=memaddrs s /\be x=be s /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory s a) /\
evaluate(push_address,x)=(r,z) /\Yl t=Yl z.
Proof.
intros C Ev Emp Run Flow.
change(evaluate(Seq Ybdp address_tail,s)=(r,t))in Run.
destruct(YoZ Ybdp address_tail s t r
ltac:(apply(Yzt _(@YmM F 16));vm_compute;reflexivity)C Run Flow)as(y & Clear & Tail).
destruct(YekW s y ev empty C Ev Emp Clear)as(G & W).
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(YhxW y t r(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)Tail Flow)as(x & z & Mem & Gl & Dx & Bx & Cx & Push & End).
intros M;exists x,z.
assert(Mx:mapped x)by(split;[rewrite Cx;exact(proj1(YP _ _ _ _ Clear M))|rewrite Dx;exact(proj2(YP _ _ _ _ Clear M))]).
refine(conj Mx(conj _(conj _(conj _(conj _(conj Push End)))))).
- exact(eq_trans Gl G).
- exact(eq_trans Dx D).
- exact(eq_trans Bx B).
- intros a I;rewrite Mem;exact(W a I).
Qed.
End Qam0.

Module QaPZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJh QaPg Qam0 Q8v Qaf6 QY Q44 QU Qke Q1S Qarq QZ QbF Qap Qak QaE Qnl Qay3 QaM Qbp QN QbWQ Qhz Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Import lemmas.

Definition call_data_exp:exp 64:=match Yby with Seq _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition sender_read:=Dec(strlit "msg")One(Yf3 112)
(Dec(strlit "sender_address")One YRW sender_site).
Lemma YbyT:Yby=Seq size_guard
(Dec(strlit "call_data")One call_data_exp
(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq Ybdp sender_read))).
Proof. reflexivity. Qed.

Definition YHA(en x:S)ev:Prop:=
globals x=globals en /\memaddrs x=memaddrs en /\be x=be en /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory en a).

Lemma sender_path(en x:S)ev bs msg:
code en=Yi ->YG ev ->YD en ev ->Ybd en ->
Yxz en ev msg bs ->w2n msg+176<=scratchStart ->
caller_path account_mark sender_site x Yby en ->
YHA en x ev /\exists addr,Ya x(strlit "sender_address")addr /\YcL bs addr.
Proof.
intros C Fr Ev(w & Empty) (pm & addr & Ptr & Field & Key & Loc)Bound Path.
rewrite YbyT in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(YcTL _ _ _ _ _ Guard)as ->.
destruct(YS3 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(YS3 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(YS3 _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(YS3 _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(YekW(set_var(strlit "empty")empty(set_var(strlit "call_data")cd en))y ev w C Ev Empty Clear)as(G & W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:YD y ev)by(unfold YD;rewrite G;exact Ev).
assert(P:Yj y ev 112=panSem.Word pm).
{ unfold Yj;rewrite W;[exact Ptr|].
intros i I Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
assert(A:Yj y pm 32=panSem.Word addr).
{ unfold Yj;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal(@w2n 64))in Eq.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite(Yq ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qay3.loaded_word y _ _ pm m(Ydy y _ _ 112 Ey)P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in *.
assert(M:Ya z(strlit "msg")pm)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qay3.loaded_word z _ _ addr v(Ybc z _ _(n2w 32)M)A ReadAddr)as ->.
exists addr;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Key].
Qed.
End QaPZ.

Module QZi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaPg QaM Qbu QaJh QaPZ Qaf6 QT QU Qke QWA QbF Qap QaE Qnl QQ QeV Qbp Qab QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Definition after_sender:=match sender_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition sender_args:=[Var Local(strlit "sender_address"):exp 64].
Lemma sender_binding:sender_site=DecCall(strlit "sender")One(strlit "get_account")sender_args after_sender.
Proof. reflexivity. Qed.

Definition Yg39(en mid:S)ev bs r:Prop:=
exists x ls rt z val last addr,
caller_path account_mark sender_site x Yby en /\reached Yby en sender_site x /\YHA en x ev /\
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt /\
reached Yby en(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\
Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\YcL bs addr /\
evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
reached Yby en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
Yl mid=Yl last.

Lemma Yk6K(en mid:S)ev msg bs r:
mapped en ->YG ev ->YD en ev ->Ybd en ->
Yxz en ev msg bs ->w2n msg+176<=scratchStart ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
Ye6g en mid r ->Yg39 en mid ev bs r.
Proof.
intros M Fr Ev Emp Target Bound Flow(x & y & Path & Site & Bind & Exit).
destruct(sender_path en x ev bs msg(proj1 M)Fr Ev Emp Target Bound Path)as(Clear & addr & A & Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,QJ.entry_call x(strlit "get_account")sender_args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
Yl y=Yl last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _(conj _(conj Key(conj Run(conj _(conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(b,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End QZi.

Module QaVk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaPg QaM Qbu QaJh QaPZ Qaf6 QT QU Qke QWA QbF Qap QaE Qnl QQ QeV Qbp Qab QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Import QZi QeV QBF.

Definition YdnV:=match after_sender with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YdnY:after_sender=DecCall(strlit "insufficient")One(strlit "u256_lt")YdnV gc_t1.
Proof. reflexivity. Qed.

Lemma YfF0(s z:S)b ls rt r:
code s=Yi ->QJ.entry_call s(strlit "u256_lt")YdnV b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,z) ->Yl z=Yl s.
Proof.
intros C(vs & A & Look & _)Run.
assert(Fn:FLOOKUP Yi(strlit "u256_lt")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yh guestFn_u256_lt,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YBX(fun x:S=>x) (fun _=>false)ltac:(intros f B;discriminate B)
(Yh guestFn_u256_lt)eq_refl(set_locals ls(dec_clock s))z r C Run).
Qed.

Lemma Yh7e(s t:S)r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->
exists u last,reached after_sender s gc_t1 u /\Yl u=Yl s /\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(gc_t1,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Flow Bind;rewrite YdnY in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "u256_lt")YdnV b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t1,set_var(strlit "insufficient")val(set_locals(locals s)z))=(r,last) /\
Yl t=Yl last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ exists(set_var(strlit "insufficient")val(set_locals(locals s)z)),last.
refine(conj _(conj(YfF0 _ _ _ _ _ _(proj1 M)Entry Run)(conj _(conj Tail End)))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:Yeu(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(Yjh(b,set_locals ls(dec_clock s))(proj1 M)(Yrw s _ YdnV b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.

Import QatO.
Lemma YkFr:
YaBm=Seq Yamw(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.

Lemma YeZk(s t:S):evaluate(YaBm,s)<>(None,t).
Proof.
rewrite YkFr;intro E.
destruct(seq_split _ _ _ _ _ E)as[(m & _ & Run)|(Bad & _)];[|contradiction].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.

Definition YaqI(s t:S)r:Prop:=
exists u last,reached after_sender s Ygs u /\Yl u=Yl s /\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(Ygs,u)=(r,last) /\Yl t=Yl last.

Lemma Ydae(s t:S)r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->
(exists u last,Yl u=Yl s /\evaluate(YaBm,u)=(r,last) /\Yl t=Yl last) \/
YaqI s t r.
Proof.
intros M F E;destruct(Yh7e s t r M F E)as(u & last & Visit & Eq & Keys & Run & Exit).
rewrite(proj2 gc_cut1)in Visit,Run.
destruct(seq_split _ _ _ _ _ Run)as[(m & Guard & Tail)|(_ & Guard)].
- pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(YeZk u m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-.
right;exists u,last;exact(conj R(conj Eq(conj Keys(conj Tail Exit)))).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct F as[(v & ->)|(v & ->)];destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard;
destruct(negb _)in Guard;try solve[rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;discriminate Guard];
left;exists u,last;exact(conj Eq(conj Guard Exit)).
Qed.
End QaVk.

Module QduA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QauI Qxq QanJ QT Qpd QXl Qax Qap Qbu Qgx QQ QjR QWx QEI Qamd Qab ReachKey Qao QJ QN Qy8 Qact.
Import QbV QU Qae QyJ QGP QWp QZ.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Definition YbEz(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")
|_=>false end.
Definition YiaS:=Eval vm_compute in grow_bad YbEz[]20.
Definition YbWF f:=negb(Ydv YiaS f).
Definition Yfgs op q:=YbEz q && match q with
|panLang.DecCall _ _ _[Var Local name]_=>negb(bool_decide(name=Ygx op))
|_=>true end.

Example cost_closed:forallb(YaE YbEz YbWF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_cost_scan op:(op=241 \/op=242) ->
donly YbEz YbWF 8(Yey op)=true /\
rrk_check YbEz YbWF(fun _=>true)(fun _=>true)(Ygx op)(YJN op)=true /\
forallb(YaE(Yfgs op)YbWF)(functions guestAst)=true /\
excludes_site(Yfgs op)YbWF(Yey op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma YiUb {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YG ev ->
YfD e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(YaVF op Op)as(Cut & _ & Scan & _).
destruct(funds_cost_scan op Op)as(Only & Check & Closed & No).
assert(Mk:YbEz site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Yaqs YbEz YbWF(Ygx op)cost_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(YbO0 YbEz YbWF(fun _=>true)(fun _=>true)(Ygx op)(YJN op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold Yaw4;intros;exact I)cost_closed(YJN op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)No At)as E.
unfold Yfgs in E;rewrite Mk in E.
assert(Args:args=[Var Local(Ygx op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.

Lemma YiaU(e:state 64 HostMemory.HostMemory)ev bs tx p ls rt:
mapped e ->YG ev ->Ya e(strlit "addr")(ev+n2w 240)%w ->
QJ.entry_call e(strlit "ext_code_of")[Var Local(strlit "addr")]p ls rt ->
YD2 bs tx(set_locals ls(dec_clock e)).
Proof.
intros M(Floor & Roof & _)Key(vs & Av & Look & _).
exists(ev+n2w 240)%w;split.
- cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
- left;change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QduA.

Module QarQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QcH QDj QaaU QUK Qbrr QCE Qas QT QXl QGP Qel Qfq QZ Qap QbqW QaE Qgx QaD QhE QdL QQ Qv3 Qab Qao QJ Qac Qag QkZ QN Qaq QG Qet Qad Qam.
Import QduA QU Qkl Qaw Qxq Qbu QWp QblF QaBH QaBn QSD Qaf6 Qbf QaZQ Qgf QyH QbA Qaaf.
Import QR9.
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


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yakx ev rec a(x y:S):
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
fresh_step x y ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After Step((Wa & Lx & (((Rt & Cache & Idx) & Handles) & O & L) & Saved) & Bg).
destruct(Ye64 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y
Fr Gap Clear Before After Step(conj(conj Wa Lx)Bg))as((Wy & Ly) & By).
destruct Step as(hp & stop & Frame & Keys & Hi).
pose proof(YHi x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt Frame)as Ry.
destruct Frame as[H P Al Bounds _ _ D B Keep].
destruct(proj2(Ycu0 bs pl rows n bo arr tx log builder msg fence first x y hp Rt Ry H D B
(fun q _=>Keep q))O L)as(Low & Rest).
refine(conj(conj Wy(conj Ly(conj(conj(conj(conj Ry _)_)Rest) (YpA s x y ev msg Saved(conj Low _)))))By).
- exact(YcgS x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt H P(proj1 Bounds)Cache Idx D B(fun q End _=>Keep q End)).
- pose proof Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall j,j+8<=176 ->Y8(memory y)msg j=Y8(memory x)msg j).
{ intros j Off;unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
- intros q High;apply Hi;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
Qed.

Lemma Ykp ev rec a(x y:S):
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After E D B((Wa & Lx & (Ix & Rest) & Saved) & Bg).
destruct(Yc9n s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Fr Gap Clear Before After x y E D B(conj(conj Wa Lx)Bg))as((Wy & Ly) & By).
destruct(YaCS x x y tx msg(conj eq_refl Rest)E D B)as(Low & More).
refine(conj(conj Wy(conj Ly(conj(conj(lookup_handles_data x y _ _ _ _ _ _ _ _ _ _ _ _ Ix E D B)More)
(YpA s x y ev msg Saved(conj Low _)))))By).
intros q _;exact(f_equal(fun m=>m q)(f_equal fst E)).
Qed.
Definition YgzU(h:S)f0 ev:Prop:=
exists u a site f args x p ls rt val z,
YG ev /\w2n u+104<=w2n ev /\
Yel ev u a /\Yen ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args /\
reached(before_mark YbU(Yh f0))h site x /\Live ev u a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~YD2 bs tx(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.

Theorem YaJY h op ev:
(op=241 \/op=242) ->let f0:=Yaz op in
Yl h=Yl s ->Y7 s ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
mapped h ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YgzI s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YgzU h f0 ev.
Proof.
intros Op f0 E Ga Root Mh Before After Safe(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Cold & Site & Ext & Sender & Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Addr:Ya en(strlit "addr")(ev+n2w 240)%w).
{ exact(YiUb op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args _ ls rt At Here Enter). }
exfalso;apply Lost.
refine(YZ4 en z val(Live ev rec a)Mx Run
(fun u v=>Ykp ev rec a u v Fr Gap Clear Before After) (fun u I=>proj2(proj2 I))
(fun u v=>Yakx ev rec a u v Fr Gap Clear Before After)_).
intros b l ty v y Ent Body.
assert(AtEn:Live ev rec a en)by exact(Ykp ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX).
assert(Call:YJ Yiu(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
exact(Safe rec a _ _ en b l ty v y Fr Gap Clear Call Path AtEn Ent Body
(YiaU en ev bs tx b l ty Mx Fr Addr Ent)).
Qed.
End Loss.
End QarQ.

Module Q8M.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj Qf3 QUK QaJR Qbrr Qvg Qas QT Qah QU Qfq QbSe QTI Qan Qap Qaj QaD Qhk QQ Qa6 Qgf Qab Qai QJ QaW Qaa QN QbCZ QbJO QG Qaz.
Import QaBn Quw Qeu Qma.
Import QyH QaV Qao Qam QKJ Qom QhS Qxp QjM QZ Qb8 Qkb QkZ QbQ Qaw QY Qbr QeV QWp Qbu.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YPK(s t:S)ev rec:
Yaw s ev rec ->w2n rec+104<=w2n ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->record_words s t rec.
Proof.
intros St Gap Keep i I;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt ev);lia);pose proof(Ycz s ev rec St);lia.
Qed.
Lemma YpK(s x t:S)rec:record_words s x rec ->record_words x t rec ->record_words s t rec.
Proof. intros A B i H;exact(eq_trans(B i H)(A i H)). Qed.

Lemma Y1T(start x z:S)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).

intros i I;unfold Yj;apply Hz.
all: pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
try(intro Eq;apply(f_equal w2n)in Eq);
rewrite ?Yq in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yb8j input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz x ev rec St)as Low.
intros i I;unfold Yj.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(YaYD input ctxt s0 k sys sys en z target v(rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Q8M.

Module QUL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaVk QZi QaeS Qaf6 QWp QarQ QaeR QKJ Q8M QUK Qas QY QT QU Qke Qb8 Qap QaD Qa0 QBF QQ QeV Qab QJ Qac Qag QbA Q9n QN Qa7.
Import Qkh QOR QaR.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ynr:=[Var Local(strlit "contract_address"):exp 64].
Definition Ys4:=panLang.Call(Some(None,None))(strlit "warm_address")Ynr.
Definition Y9J:=match Ygs with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma Y9y:Ygs=Seq Ys4 Y9J.
Proof. reflexivity. Qed.

Theorem YkXa(x t:S)ev rec a ca:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya x(strlit "contract_address")ca ->
Ywu x(Y8(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(Ys4,x)=(None,t) ->
YeG x t bs tx msg fence first /\Live ev rec a t /\record_words x t rec /\
(forall q,scratchStart<=w2n q ->memory t q=memory x q).
Proof.
intros M Fr Gap Cls Before After Key Safe((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga)Write.
unfold Ys4 in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")Ynr p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[Ynr extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a Ynr p l sh _
M Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body I
(ex_intro _ ca(conj Arg Safe)))as((Wz & Dz & Lz) & Bg).
destruct(Yag0 x z ev Ynr p l sh val bs pl rows n bo arr tx log buf msg fence first ca
M Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split.
{ assert(Self:Yt7 x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split|split]|exact(conj Bf Ga)].
- intros owns R;exists owns;auto.
- exact(conj(proj1(proj2 Wa))(conj(proj1(proj2(proj2 Wa)))eq_refl)).
- split;intros;assumption.
- exact Lx. }
pose proof(Y2i x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a Ynr p l sh _
M Fr Gap Cls Before After Self Enter Body I(ex_intro _ ca(conj Arg Safe)))as Back.
intros owns R;destruct(proj1(proj1(proj1 Back))owns R)as(more & Rz & Ext).
exists more;exact(conj(YgR z(set_locals(locals x)z)bs tx msg fence first more eq_refl Rz)Ext). }
split;[|exact(conj(YPK x z ev rec(proj1(proj2 Wa))Gap High)High)].
refine(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z(set_locals(locals x)z)
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
Qed.

Definition Yhoq(post last:S)ev rec ca o:Prop:=
exists u w final,
reached after_sender post Ygs u /\Yl u=Yl post /\
evaluate(Ys4,u)=(None,w) /\reached after_sender post Y9J w /\
Ya w(strlit "contract_address")ca /\Live ev rec(ev+n2w 112)%w w /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,YZ w bs tx msg fence first owns /\owns ca 24) /\
evaluate(Y9J,w)=(o,final) /\Yl last=Yl final.

Theorem Ybi3(post last:S)ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya post(strlit "contract_address")ca ->Ywu post(Y8(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,YZ post bs tx msg fence first owns /\owns ca 24) ->
YaqI post last o ->Yhoq post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow(owns & R & Own) (u & final & At & Eq & Loc & Run & Exit).
pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite Y9y in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w & Warm & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold Ys4 in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(Yjh(Ys4,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya;rewrite Loc by discriminate;exact Key).
assert(SafeU:Ywu u(Y8(memory u)ev 168)ca).
{ change(Ywu(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
destruct(YkXa u w ev rec _ ca Mu Fr Gap Cls Before After KeyU SafeU Lu Warm)as(Pres & Lw & Rec & High).
destruct(Pres owns(YgR post u bs tx msg fence first owns Eq R))as(more & Rw & Ext).
exists u,w,final;refine(conj At(conj Eq(conj Warm(conj _(conj _(conj Lw(conj _(conj _(conj(ex_intro _ more(conj Rw(Ext ca 24 Own)))(conj Tail Exit)))))))))).
- rewrite Y9y in At;exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)).
- unfold Ya;rewrite(Yhv _ _ _ _ Warm);exact KeyU.
- intros i I;
unfold Yj;rewrite <-(f_equal memory Eq:memory u=memory post);exact(Rec i I).
- intros q Q;rewrite <-(f_equal memory Eq:memory u=memory post);exact(High q Q).
Qed.
End Loss.
End QUL.

Module QaKI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QUL QT QU QWA QQ QeV Qbp QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Definition YRv:=match Y9J with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yae2:Y9J=DecCall(strlit "alive")One(strlit "is_account_alive")Ynr YRv.
Proof. reflexivity. Qed.

Theorem Ycz5(s t:S)r ca:
mapped s ->Ya s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(Y9J,s)=(r,t) ->
exists ls z val last,
let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "alive")val(set_locals(locals s)z)in
reached Y9J s(Yh guestFn_is_account_alive)en /\
Ya en(strlit "addr")ca /\
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return val),z) /\
reached Y9J s YRv post /\Ya post(strlit "contract_address")ca /\
evaluate(YRv,post)=(r,last) /\Yl t=Yl last.
Proof.
intros M Key Flow Bind;rewrite Yae2 in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "is_account_alive")Ynr b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(YRv,set_var(strlit "alive")val(set_locals(locals s)z))=(r,last) /\
Yl t=Yl last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[Ynr extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:Yeu(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yjh(b,set_locals ls(dec_clock s))(proj1 M)(Yrw s _ Ynr b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End QaKI.

Module QcHl.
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
Import QbP QT Qa2 Qax QTI QdK Qcu QbO QQ QfC Qf1 QhJ QaS Qcm QNg QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Example paid_opt_frame_globals:
call_global_check(strlit "ev")(enabled(YEu(strlit "ev")))(Yh guestFn_get_account_optional)=true /\
call_global_check(strlit "cur_cont")(enabled(YEu(strlit "cur_cont")))(Yh guestFn_get_account_optional)=true /\
call_global_check(strlit "evm_empty")(enabled(YEu(strlit "evm_empty")))(Yh guestFn_get_account_optional)=true /\
call_global_check(strlit "frame_mem_ptr")(enabled(YEu(strlit "frame_mem_ptr")))(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example paid_opt_scratch_check:arena_check YbGu(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Example paid_opt_heap_checks:
YjK[] (Yh guestFn_get_account_optional)=true /\YhO(Yh guestFn_get_account_optional)=true /\
excludes_site YlV Yl9(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgAc {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Ya35 Yaq9(YaVj sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ paid_opt_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem YgAa {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yh guestFn_get_account_optional,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct paid_opt_frame_globals as(G1 & G2 & G3 & G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbD _ _(@Yms F _)_ G1 s t r C Run).
- exact(YbD _ _(@Yms F _)_ G2 s t r C Run).
- exact(YbD _ _(@Yms F _)_ G3 s t r C Run).
- exact(YbD _ _(@Yms F _)_ G4 s t r C Run).
Qed.

Theorem YgAb {F}(s t:state 64 F)low ret:
code s=Yi ->YaG low(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->YaG low(globals t).
Proof.
intros C Init Run;destruct paid_opt_heap_checks as(A & B & Cc).
exact(Yhk _ s t low ret C A B Cc Init Run).
Qed.
End QcHl.

Module QaOH.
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
Import QdV QaB Qcp Qas QT QU QQ Qn5 QKg Qab Qip QJ QfY Qac Qnu QaG QN QaO QaA8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>YeR x tx 8 20).
Local Abbreviation BK:=(fun x:S=>YeR x bs 72 20).
Variables(root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y,RM x ->Yl y=Yl x ->P x ->P y.
Hypothesis Tx:forall x y key,RM x ->RM y ->mapped x ->TK x key ->Ya x(strlit "addr")key ->
evaluate(YdR 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v,RM x ->RM y ->mapped x ->BK x key ->Ya x(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y /\P y.

Lemma Yb84(s t:S):RM s ->Yl t=Yl s ->P s ->RM t /\P t.
Proof.
intros R E I;exact(conj(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ E R)(Frame s t R E I)).
Qed.

Lemma YdSh(s t:S)key:
RM s ->mapped s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->P s ->
RM t /\TK t key /\BK t key /\P t.
Proof.
intros R M K B A Run I.
destruct(YaDQ s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M R K A Run)as(T & Kt).
exact(conj T(conj Kt(conj(Yfe8 s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key R B(or_introl eq_refl)M A Run)(Tx s t key R T M K A Run I)))).
Qed.

Lemma Ye0t(s t:S)key ret:
reached root start block_lookup_tail s ->RM s ->BK s key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Yb84 s t Tables Same I).
- destruct(Yb84 s mark Tables Entry I)as(Rm & Im).
pose proof(path_mapped _ _ _ _ Map AtMark)as Mm.
pose proof(Ynf s mark bs 72 20 key Entry Phase)as Bm.
destruct(Ya8M mark marked bs pl rows n bo arr tx log builder msg fence first
key value Mm Rm Bm Key Write)as(Rz & _).
destruct(Yb84 marked before Rz Next(Block mark marked key value Rm Rz Mm Bm Key Write Im))as(Rb & Ib).
destruct(Witness before done_ ret AtWitness Rb Read Ib)as(Rd & Id).
exact(Yb84 done_ t Rd Exit Id).
Qed.

Theorem Y6t(s t:S)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
TK s key ->BK s key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(YdSh s u key Tables Ms Phase B Addr Mark I)as(Ru & Ku & Bu & Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Yb84 u t Ru Same Iu).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
destruct(Yb84 u mark Ru Entry Iu)as(Rm & Im).
destruct(YdSh mark marked key Rm Mm(Ynf u mark tx 8 20 key Entry Ku)
(Ynf u mark bs 72 20 key Entry Bu)AddrM MarkM Im)as(Rz & _ & Bz & Iz).
destruct(Ye0t marked last key value AtBlock Rz Bz
(YCw mark marked key AddrM MarkM)Read Iz)as(Rl & Il).
exact(Yb84 last t Rl Exit Il).
Qed.
End Account.
End QaOH.

Module QctO.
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
Import QdV QaUw Qa5t Qbh6 QaOH Qcp Qas QY QT QU QlY QaI QQ QJ Qac Qnu QaG QaR QN Qaq Qar QHF QaO Qad Qcd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>YZ x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YA b len a ->memory y a=memory x a) ->P x ->P y.

Lemma Yc0B(s t en fin:S)base off key ret:
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
YeR s base off 20 key ->
(forall tab,Yaj s base off tab ->YagF en bs tx tab /\Ya en(strlit "t")tab) ->
Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Own s /\P s ->Own t /\P t.
Proof.
intros M Entry Exit(hp & r & H & Slot & R & W & Q)Pick Key V Body(Tables & I).
destruct(Pick _ Slot)as(A & T).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Target:mark_key en(Yv r)key).
{ exists hp,r;split;[change(Yo(Yl en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(YhL s en hp r Entry R)(or_intror Q))). }
destruct(YaIs en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)A(YaaE en O _ key Target)T Key V Body)
as(Final & Protected & _).
split;[exact(Yui fin t bs tx msg fence first O Exit Final)|].
refine(Carry s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.

Theorem YgT4 root(start s t:S)key ret:
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->
YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Y6t bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0 & I0);split;[exact(Yui x y bs tx msg fence first O E O0)|].
exact(Carry x y(fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _)_ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(YkP x y 8 "addr" tx(Yv row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(Yc0B x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yj(Yl en)tx 8=Word(Yv row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _)_ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(Yoj x y bs(Yv row)val(proj1 M)Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as <-.
refine(Yc0B x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yv row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
End QctO.

Module Q9t.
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
Import QctO QT QU QQ Qsk QJ Qnu QaG QaR QN Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem resident_frozen {F} root(start s t s0:state 64 F)base key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(YgT4 bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR
(frozen owns base s0) (frozen_owned owns base s0)root start s t key ret Map Visit Tables Phase Block Addr Run _(conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit(conj Rx Own)Read).
Qed.
End Q9t.

Module QcHm.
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
Import Q8h Qig QlV QcH QjB Q9F Q9t Qcp QT Qah QU Qan Qaj Qlj QMX QQ QbZ Qsk QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN QG Qad Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Ye0B input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YQ guestAst _ initial D)).
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(YjS input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(QMX.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(YwJ input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yaa4 en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(YaTD ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & N & Grow & _).
unfold Yo in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia.
Qed.
End QcHm.

Module QbOL.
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
Import QdV QaB QT QU Qap0 Qaj QQ QbZ QKg Qab Qai QJ QfY Qac Qbs Qnu Qaa QaG QN Ql2 QG QaO QacX Qach.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Local Definition optional_tail_h:=Ymp(Yh guestFn_get_account_optional).
Theorem Ya8v input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->YeR en tx 8 20 target ->
Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail_h en result rv eq_refl Run)as(after & Mark & Tail).
destruct(YaDQ en after bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra & Next).
pose proof(YalE en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YaeJ en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Ywm)by(unfold Ywm;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yxt _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YaDQ m z bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm
(Ynf after m tx 8 20 target Fm Next)K2 Write)as(Rz & _).
pose proof(YalE m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YaeJ m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya4 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YdjP input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End QbOL.

Module Qcau.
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
Import QdV QaBH QaOH QT QU Qan Qaj QMX QQ QbZ Qab Qai QJ Qnu Qaa QaG QKO QN Qar QG QaO Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yc5X input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YaI5 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YaI5 bs pl rows n bo arr tx log builder msg fence first).
pose proof(@paid_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(paid_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(Ybg x tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(YkP x y 8 "addr" tx(Yv item)addr(proj1 Mx)TG Slot A Mark)
as(en & fin & ret0 & Tab & Key & V & Entry & Body & Exit).
exact(YePG bs pl rows n bo arr tx log builder msg fence first x y en fin _ _ _ R T Mx Entry Exit(or_intror(or_introl(proj2 Slot)))Tab Key V Body).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(YePi bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(Ycu0 bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qcau.

Module QctP.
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
Import Qwh QaOH QarH QT QU Qan Qaj Qhk QrT QQ Qab Qai QJ QaW QeR Qnu QN QG Qaz QaO QTw QatV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.





Theorem YgTZ input ctxt s0 k sys s t rv key lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n bs<=w2n(YE bs) ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->
YdG t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor Low(R & C & Idx)Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=YE bs).
refine(Y6t bs pl rows n bo arr tx log builder msg fence first main sys Ms
(fun x=>YfC x tx buf /\YbS x bs tx)_ _ _ _ s t key rv Site R Tk Bk Addr Run(conj C Idx)).
- intros x y _ E(A & B);exact(conj(YiI x y _ _ E A)(YdD x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark(Cache & _ & Bl).
pose proof(Y0A x y bs pl rows n bo arr tx log builder msg fence first buf
(Build_record_table 8 20 24 32) "addr" a Rm Cache(or_introl eq_refl)eq_refl Mx A Mark)as Cy.
pose proof(Y4G x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" a Rm Bl(or_introl eq_refl)Mx A Mark)as By.
destruct(YaDQ x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 a(or_introl eq_refl)ltac:(cbn;lia)Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark(Cache & Ac & _).
pose proof(Yaqe x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(Ya2p x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(Ya8M x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read(Cache & Index).
pose proof(YaN _ _ _ _ Hit)as End;rewrite Read in End;cbn[snd]in End.
exact(YcAa input ctxt s0 k sys x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D Sys Hit U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
End QctP.

Module QVU.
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
Import QaA Qb9 Q9t QT QU Qan Qaj QMX QQ QbZ Qsk QTy Qab Qai QJ Qh5 Qnu Qaa QKX QaG QaR QKO QN QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Theorem resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall O:word 64->N->Prop,YZ s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YZ t bs tx msg fence first O /\frozen O bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yaa4 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
exact(resident_frozen(Yh guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
Qed.

Theorem YaKe input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yb1 s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
apply(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
exact(proj1(proj2(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88))).
Qed.
End QVU.

Module QctQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QbOL QctP QVU Qcj QT QU Qan QZ Qap Qaaf QdN Qa6 Qgf QaWY Qai QJ QaW QbA Qnu Qaa QN Qaq QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yi evaluate.
Theorem YgT7 input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account_optional in
reached QG.entry_call start main sys ->reached main sys opt en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yee en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->YeR en tx 8 20 target ->YeR en bs 72 20 target ->
YG child ->YcZ en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix & Handles)Key Tk Bk Fr(_ & (floor & Rows) & Links)Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(YgTZ input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia)Ix Tk Bk Key Run)as It.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
pose proof(YaN _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_ & _ & Keep).
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory en)msg off).
{ intros off Fit;unfold Y8;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qaaf.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ygur input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first child target sp
D At U P Low(conj F(conj B Align)) (conj R(conj Links(ex_intro _ floor(ex_intro _ rowA(ex_intro _ rowB(conj Fit Rows))))))
(or_intror Tk)Key(or_intror Bk)Sp Cap Run)as(_ & stop & a & b & _ & New).
exists a,b;split;[exact(proj1 It)|split;[exists stop;exact New|]].
assert(High:forall off,off<=176 ->Y8(memory t)child off=Y8(memory en)child off).
{ intros off Bound;unfold Y8;apply f_equal.
apply(Ya8v input ctxt s0 k en t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Tk Key Sp);try assumption;rewrite Yq by lia;lia. }
unfold Ybf;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End QctQ.

Module QduB.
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
Import QaA Qa6Q Q9F QVU QT QU QaOF QzN QqH Qan Qai Qaf QJ Qnu QaG QN Qaq QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Theorem YkKz input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YtL t bs pl rows n bo arr tx log builder msg fence first L /\
frozen(YFn(YR bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YA in Cell;lia.
Qed.
End QduB.

Module QcZ7.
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
Import QaA Qbpm Qbzv QaOH QT QU Qan Qaj QMX QQ QbZ Qab Qai QJ Qnu Qaa QaG QKO QN QG QaO Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YgT6 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yaov bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yaov bs pl rows n bo arr tx log builder msg fence first).
pose proof(@YbwF HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run(YaQw bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YaQw bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Be & _).
refine(Yc3g bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+ intro a;exact(YaCP x y bs tx msg fence first
(YR bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark tx 72 a(or_introl(or_intror(conj eq_refl eq_refl)))).
+ intros hp;exact(YcEr x y bs tx msg fence first
(YR bs pl rows n bo arr tx log builder fence first)hp(Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark(or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(YeUT bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(YcwZ bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End QcZ7.

Module Qao2.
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
Import Q9F Qbdq QaV2 QduB QcZ7 QT QU QaOF Qqa Qan Qp7 QaD Qai Qaf QJ Qnu QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YkKJ input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yo s hp ->YagJ s t tx hp ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(YkKz input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & Ptr & Grow & _).
pose proof(Yc7 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yguw s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YA in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YA in Cell;lia|].
exists log,YH;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YA in Cell;lia.
Qed.
Theorem Yax1 input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(YgT6 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(YkKJ input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
End Qao2.

Module QctR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj Qf3 QcHl Qaf6 QWp Qb9 QcHm QbOL Qcau QctQ QVU Qao2 Qbrr Qvg Qas QY QT QU Qan QZ Qap Qaj QaD QQ Qa6 Qab Qai QJ QaW Qnu Qaa QN QkW QG Qet Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem YgTY input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YeR en tx 8 20 target ->YeR en bs 72 20 target ->
C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->
Yb1 en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Kp Kb
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YgT7 input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Kp Kb Fr Linked Sp ltac:(lia)Run)as(Iz & aa' & ak' & Lz).
pose proof(YaKe input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)as Own.
assert(R:YeG en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(Ya8v input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
destruct(proj2(Yc5X input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
split;[exact Own|split;[exact High|]].
pose proof(YgAa en z _(proj1 M)Run)as Keys.
pose proof(YgAc en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(YpL o en z _ _ _ _ _ Reg R)|].
refine(YaoA en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(YpA o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
* intros L I;exact(Yax1 input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(Ye0B input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(Yio en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold Ymm in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(YgAb en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End QctR.

Module Qcav.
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
Import Qbe QDj QaV9 QWp QarQ QctR Qvg Qas QT QU Qan Qap Qaj QaD QQ Qa6 QOR Qab Qai QJ Qag Qaa QmP QaR QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.
Theorem Ycy8 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Held z /\C z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns & R & Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:YZ x bs tx msg fence first owns)
by(exact(Yiz en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YST x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk & Bk).
destruct(YgTY input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Tk Bk Lx B)as(Res & High & Mid).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
{ exists owns;split;[|exact Own].
refine(YgR last _ bs tx msg fence first owns _ _);[reflexivity|].
refine(Yiz y last bs tx msg fence first owns(Res owns Rx)Dom Byte _ _).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)). }
split;[apply(Move y);assumption|].
intros q Small;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(High q Small)].
Qed.
End Qcav.

Module QbDf.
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
Import QDj QaKI QZi QUL QaeS QWp QarQ Qcav Qvg Qas QT QU Qfq Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition Ybnr(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YRv v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YRv,v)=(o,final) /\Yl last=Yl final.

Theorem Yc3H input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yhoq s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
Ybnr post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & _ & High & (owns & R & Own) & Run & Exit).
destruct(Ycz5 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ycy8 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))).
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(Ycz s ev rec St)Q))).
- exists more;exact(conj(YgR z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QbDf.

Module QPY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qaf6 QWp QSD QPW QaEf QaAU QUK Qas QY QT Qap QaJ QaF QbV QaE QbQ QWz QaD QTs QdN QgR Q3J QbA QmP QaR QN Qaw Qa7.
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

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition gas_step(x z:S)ev:Prop:=
globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory z a=memory x a).

Lemma YhYR(x z:S)ev r:
code x=Yi ->YD x ev ->
evaluate(Yh guestFn_charge_state_gas,x)=(r,z) ->gas_step x z ev.
Proof.
intros M A Run;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(conj(YaF8 x z r M Run)(conj D(conj B(YF7 x z ev _ YabE r M A
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run)))).
Qed.

Lemma gas_store(x z:S)ev dst val:
YuS[64;72;192]dst val=true ->YD x ev ->
evaluate(panLang.Store dst val,x)=(None,z) ->gas_step x z ev.
Proof.
intros Safe Ev Run.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ x ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(conj(proj2(Ybi _ _ _ _ Run))(conj D(conj B
(fun addr Far=>proj2(proj2(YbE _ _ _ _ _ _ A V Run))addr(Far i In))))).
Qed.

Lemma YafZ ev rec(x z:S):
YG ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
gas_step x z ev ->Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w z /\
(forall q,w2n rec<=w2n q ->(forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w) ->memory z q=memory x q) /\
(forall owns,YZ x bs tx msg fence first owns ->YZ z bs tx msg fence first owns).
Proof.
intros Fr Gap Before After(G & D & B & W) ((Wa & ((Rows & Cache) & aa & ak & Linked) & Tx & Saved) & Bf & Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>64 ->i<>72 ->i<>192 ->Yj z ev i=Yj x ev i).
{ intros i Bound N1 N2 N3;unfold Yj;apply W;intros j J Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
assert(High:YoX x z ev).
{ intros a A;apply W;intros i I;apply Yab3;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yj z ev i=Yj x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ split;[intros q _;exact(W q)|].
intros owns R;exact(Yiz x z bs tx msg fence first owns R D B ltac:(intros;now rewrite G)Low). }
split.
2:{ split.
- unfold Yab,Y8 in Bf|-*;unfold Yj in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold Y7,YaL;rewrite G;exact Ga. }
split.
- refine(proj1(Ybmx s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YAR x x eq_refl)))).
+ intros i I Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[Yjf List.In]in I;lia.
+ intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto.
- split.
+ split.
* split.
-- intros L Seed;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
* exists aa,ak;exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+ split;[exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx
(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End QPY.

Module QRK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaKI QPY QUL QT Qke QaJ QbV QaE Qa0 QBF QTs QQ Qbp Qab QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Import ListNotations.

Definition YFg:=DecCall(strlit "deployable")One(strlit "account_deployable")Ynr gc_t2.
Definition Yam2 k:=k=strlit "contract_address" \/k=strlit "sender_address".
Definition YXG(s t:S):=forall k,Yam2 k ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Definition YlxK(s t:S)ev r:=
gas_step s t ev \/
exists u last,reached YRv s YFg u /\gas_step s u ev /\YXG s u /\
evaluate(YFg,u)=(r,last) /\Yl t=Yl last.

Lemma YcnQ(s u t:S)ev:gas_step s u ev ->gas_step u t ev ->gas_step s t ev.
Proof.
intros(G & D & B & W)(G' & D' & B' & W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun q I=>eq_trans(W' q I)(W q I))))).
Qed.

Definition Yam3 ev(p:prog 64):=forall(s t:S)r,mapped s ->YD s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,s)=(r,t) ->gas_step s t ev /\(r=None ->YXG s t).

Lemma Ydxl ev args:Yam3 ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Act F E;split.
2:{ intro Eq;subst r;intros k _;now rewrite(Yhv _ _ _ _ E). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(clock s=?0)in E;[(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)charge_lookup L)as ->.
destruct(evaluate(Yh guestFn_charge_state_gas,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(YhYR(set_locals ls(dec_clock s))z ev o(proj1 M)Act Body)as Step.
destruct o as[[| | | |v|tag ex|evt]|];try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];injection E as _ <-;exact Step.
- injection E as _ <-;exact Step.
Qed.

Lemma Ydxk ev k e:~Yam2 k ->Yam3 ev(Assign Local k e).
Proof.
intros Ne s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)end.
injection E as <- <-;split;[repeat split;intros;reflexivity|].
intros _ name H;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma Ybr5 ev dst val:YuS[64;72;192]dst val=true ->Yam3 ev(panLang.Store dst val).
Proof.
intros Safe s t r M Act F E.
assert(r=None).
{ pose proof E as B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s dst)as[[[ptr]| |]|],(eval s val)as[v|];try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate B).
destruct(mem_stores _ _ _ _)in B;[injection B as <- <-;reflexivity|destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate B]. }
subst r;split;[exact(gas_store s t ev dst val Safe Act E)|].
intros _ k _;now rewrite(proj1(Ybi _ _ _ _ E)).
Qed.

Lemma Ydxn ev p q:Yam3 ev p ->Yam3 ev q ->Yam3 ev(Seq p q).
Proof.
intros P Q s t r M Act F E.
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- destruct(P s u _ M Act(or_introl eq_refl)A)as(U & L).
assert(Au:YD u ev)by(unfold YD;rewrite(proj1 U);exact Act).
destruct(Q u t r(YP _ _ _ _ A M)Au F B)as(V & K).
split;[exact(YcnQ _ _ _ ev U V)|].
intros Eq k H;exact(eq_trans(K Eq k H)(L eq_refl k H)).
- exact(P s t r M Act F A).
Qed.

Lemma gas_if ev c p:Yam3 ev p ->Yam3 ev(If c p panLang.Skip).
Proof.
intros P s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E).
destruct(negb _)in E;[exact(P s t r M Act F E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;repeat split;intros;reflexivity.
Qed.

Definition YcnR ev(p:prog 64):=forall(s x t:S)r,mapped s ->YD s ev ->
reached YRv s p x ->gas_step s x ev ->YXG s x ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,x)=(r,t) ->YlxK s t ev r.

Lemma Yf2S ev p q:Yam3 ev p ->YcnR ev q ->YcnR ev(Seq p q).
Proof.
intros P Q s x t r M Act Site X K F E.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ax:YD x ev)by(unfold YD;rewrite(proj1 X);exact Act).
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- destruct(P x u _ Mx Ax(or_introl eq_refl)A)as(U & L).
exact(Q s u t r M Act(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))
(YcnQ _ _ _ ev X U)(fun k H=>eq_trans(L eq_refl k H)(K k H))F B).
- left;exact(YcnQ _ _ _ ev X(proj1(P x t r Mx Ax(or_intror F)A))).
Qed.

Lemma YevY ev k sh e q:~Yam2 k ->YcnR ev q ->YcnR ev(Dec k sh e q).
Proof.
intros Ne Q s x t r M Act Site X K F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|]eqn:A in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
destruct(bool_decide _)eqn:H in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(u:=st)in E end.
destruct(evaluate(q,u))as[o z]eqn:Run in E;injection E as -> <-.
assert(Loc:YXG s u).
{ intros name I;unfold u;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|exact(K name I)]. }
destruct(Q s u z r M Act(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ A(proj1(bool_decide_spec _)H)))X Loc F Run)
as[G|(m & last & Visit & V & L & R & End)].
- left;exact G.
- right;exists m,last;exact(conj Visit(conj V(conj L(conj R End)))).
Qed.

Theorem Ybr3 ev:YcnR ev YRv.
Proof.
apply YevY;[unfold Yam2;intros[H|H];discriminate H|].
apply Yf2S.
- apply gas_if,Ydxn;[apply Ydxk;unfold Yam2;intros[H|H];discriminate H|apply Ydxl].
- apply YevY;[unfold Yam2;intros[H|H];discriminate H|].
apply YevY;[unfold Yam2;intros[H|H];discriminate H|].
apply Yf2S;[apply Ybr5;vm_compute;reflexivity|].
change(YcnR ev YFg).
intros s x t r M Act Site X K F E;right;exists x,t;exact(conj Site(conj X(conj K(conj E eq_refl)))).
Qed.
End QRK.

Module Qa5x.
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
Import QbDf QPY QZi QRK QaXW QWp QKJ Qas QY QU QZ Qap QWz QaD QQ Qab QJ Qac Qaa QaR QN Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition YfN6(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFg v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YFg,v)=(o,final) /\Yl last=Yl final.

Lemma YPc(post v t:S)ev(rec:word 64):
YG ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj t ev i=Yj post ev i).
Proof.
intros(_ & End & _)Gap High(_ & _ & _ & Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+ apply High;lia.
+ intros j J Eq;subst q;cbn in J;rewrite Yq in I by lia;lia.
- intros i I;unfold Yj;rewrite Keep.
+ apply High;rewrite Yq by lia;lia.
+ intros j J Eq;apply Qa7.Ydg in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Theorem YgK7 post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yvh ev rec v last) \/
YfN6 post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:Yvh ev rec v final).
{ refine(YaQW ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto. }
exact(YvY ev rec v final last Back(YIL ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YPc post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qa5x.

Module QPl.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Open Scope N_scope.
Local Opaque Yi evaluate.


Record fresh_output {F}(x z:state 64 F)(hp stop:word 64):Prop:={
fresh_old : Yo x hp;
fresh_new : Yo z stop;
fresh_aligned : aligned 3 stop;
fresh_span : w2n hp<=w2n stop<=w2n Yy;
fresh_globals : forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;
fresh_domain : memaddrs z=memaddrs x;
fresh_byte : be z=be x;
fresh_low : forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;
fresh_high : forall a,scratchStart<=w2n a ->memory z a=memory x a
}.

Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

Lemma YdwY i:i<=232 ->Yj z ev i=Yj x ev i.
Proof.
intros Bound;unfold Yj;apply(fresh_high _ _ _ _ Out).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YbZA(s:state 64 F):
forall a,w2n rec<=w2n a ->
cellP x ev rec a(memory s a) ->Yab x ev ->Y7 x ->
cellP z ev rec a(memory s a) /\Yab z ev /\Y7 z /\record_words x z rec.
Proof.
intros a LevelA(Stack & Bank & Cell)Buffer(h & fp & sp & (H & Fp & Sp) & L & _ & A & B & C & _ & Al & Als).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)H)as Eq;subst h.
pose proof(fresh_globals _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V & R & _) & _ & e & r & E & T & _ & Low & _).
unfold YD in V,E;rewrite R in T;now injection T as <-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)
by(intros;apply(fresh_high _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;intro Bad;subst k;destruct I as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];discriminate Eq. }
split.
- split;[exact(YIs x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !YdwY by lia;exact(Bank b cap)|].
rewrite <-Cell;exact(High a LevelA).
- split.
+ unfold Yab,Y8 in Buffer|-*;pose proof YdwY as Slots;unfold Yj in Slots;rewrite !Slots by lia.
rewrite G by discriminate;exact Buffer.
+ split.
* exists stop,fp,sp;split.
-- unfold YaL;rewrite(G(strlit "frame_mem_ptr")ltac:(discriminate)),(G(strlit "scratch_ptr")ltac:(discriminate)).
exact(conj(fresh_new _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(fresh_span _ _ _ _ Out)as Span;change(w2n Yy)with scratchStart in Span.
exact(conj(N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ Out)(conj Al Als))))))).
* intros i I;unfold Yj;apply High;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
End QPl.

Module QYd.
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
Import QaB QPl Qa2 Qauo Qan QQ Qab QbN QJ Qac Qgh Qaa QN QoD QG Qad Qbo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ybeh(s t:S):
mapped s -> evaluate(YfY,s)=(None,t) ->
forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Run k Ne.
refine(YbD k _(Ybw k 5)YfY _ s t None(proj1 M)Run).
assert(E:bool_decide(strlit "heap_ptr"<>k)=true)by(apply bool_decide_spec;congruence).
vm_compute in E|-*;rewrite E;reflexivity.
Qed.

Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Lemma YclU(start sys z b last t:S)main hp rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys(Seq empty_test final_account)b ->
Yo z hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YF<=w2n hp ->
Yl b=Yl z ->
evaluate(Seq empty_test final_account,b)=(Some(panSem.Return rv),last) ->
Yl t=Yl last ->
(forall q,scratchStart<=w2n q ->memory t q=memory z q) ->
exists top,fresh_output z t hp top.
Proof.
intros Map Base Sys Post Ptr Al Lim Front Init Tail Frame High.
destruct(YaB empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:Yl t=Yl u)by exact(eq_trans Frame(Yjk _ _ _ _ End)).

assert(Heap:exists top,table_heap_frame b u hp top /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals u)key=FLOOKUP(globals b)key)).
{ assert(Pb:Yo b hp)by(change(Yo(Yl b)hp);rewrite Init;exact Ptr).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;split;[constructor;try assumption;try reflexivity;try(split;[lia|exact Lim])|];intros;reflexivity. }
assert(At:reached main sys YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }

pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(returning_empty_account_heap_frame start b u hp Map Base Root Pb Al Lim Front Empty)as(next & H & _).
exists next;exact(conj H(Ybeh b u(path_mapped _ _ _ _ Map Root)Empty)). }
destruct Heap as(top & Hframe & Keys);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
exists top;constructor;try assumption.
- change(Yo(Yl t)top);rewrite Eq;exact Ht.
- intros key Ne;change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals(Yl z))key).
rewrite Eq,<-Init;exact(Keys key Ne).
- change(memaddrs(Yl t)=memaddrs(Yl z));rewrite Eq,<-Init;exact Dom.
- change(be(Yl t)=be(Yl z));rewrite Eq,<-Init;exact Byte.
- intros q _ Bound;change(memory(Yl t)q=memory(Yl z)q);rewrite Eq,<-Init;exact(Older q Bound).
Qed.
End QYd.

Module QctS.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Import QPl.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(St:Ya0 z ev rec)
(Floor:w2n YF<=w2n bs).

Lemma YgwW(Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->YaPe x z ev rec hp Q.
Proof.
intros Keep.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(conj St(conj(G(strlit "bs")ltac:(discriminate))(conj(G(strlit "ts")ltac:(discriminate))(conj Keep(conj _ _))))).
- intros i I;apply(YdwY x z hp stop ev rec Out Fr Gap);lia.
- exists stop;exact(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))).
Qed.

Lemma fresh_layout old fresh warm:
Yf5 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.

Lemma fresh_rows address lo L:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(Ybue x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(YgwW _ _)).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(fresh_low _ _ _ _ Out);
try solve[unfold YA in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(Ycu x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YA in Cell;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
End QctS.

Module QcHn.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Import QPl QctS QlC Qf3 Qcn.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YG ev)(St:Ya0 z ev rec)
(Floor:w2n YF<=w2n bs).

Lemma Yf1i ws item kb:
w2n YF<=w2n ws ->
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low((h & H & _ & _ & Base & Ready) & Clear & Buf & q & old & fresh & warm & L & Sep).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)H)as E;subst h.
pose proof(Yc7 x hp q(fresh_old _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yh4 x z hp stop ws item Ready(proj1 Span) (G(strlit "ws")ltac:(discriminate))D B _).
intros b len a R C.
destruct(Ykw x hp ws item Base Ready b len R)as(_ & _ & End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(Ytb x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))D B _).
intros a A;exact(Mem a(N.le_trans _ _ _ Floor(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.

Lemma Yf1j(s start:state 64 F)ws item kb:
Yba start ws ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall w q key,YbB s w q key bs pl rows n bo arr tx log builder msg fence first ->
YbB x w q key bs pl rows n bo arr tx log builder msg fence first ->
YbB z w q key bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Work C w q key K.
destruct(live_cache_unique s ws item w q(proj1 C)(proj1 K))as(-> & ->).
exact(Yf1i ws item key(proj1 Work)).
Qed.
End Fresh.
End QcHn.

Module QcZ8.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Import QPl QctS Qgf Qma.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Fresh.
Context(x z:state 64 HostMemory.HostMemory)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(St:Ya0 z ev rec)
(Floor:w2n YF<=w2n bs).

Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>YjB bs pl rows n bo arr tx log buf msg fence first y).

Lemma Yf1Q:
Tables x ->Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
Tables z /\Yjt z bs pl rows n bo arr tx log builder msg fence first ev /\
Yb1 x z bs tx msg fence first /\Yk1 x z ev msg.
Proof.
intros(Ix & Order & Stg & Cr) (a & b & Linked).
destruct(YzW x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h & old & fresh & warm & L & _).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(fresh_layout x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(fresh_domain _ _ _ _ Out)as D;pose proof(fresh_byte _ _ _ _ Out)as B.
pose proof(fresh_globals _ _ _ _ Out)as G.
pose proof(fresh_span _ _ _ _ Out)as Span.
pose proof(fresh_new _ _ _ _ Out)as P.
assert(Foot:YaPe x z ev rec hp(YhQ bs tx msg((old++fresh)++warm))).
{ eapply YgwW;eassumption. }
destruct(YeGY x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm
(conj L Ix)Linked D B Foot)as((_ & It) & Link).
pose proof L as(H & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+ apply(Yhg x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ assert(Post:forall spec,List.In spec tx_rows ->YfH x tx spec ->YfH z tx spec).
{ intros spec I(q & row & Q & Slot & Row).
pose proof(Yc7 x hp q H Q)as E;subst q.
destruct(Ybg x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(YbWo x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B
(fun c C=>Keep c(YcW5 bs tx msg old fresh warm c C)))as((_ & Slt) & R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+ exact(YXT x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P
(fresh_aligned _ _ _ _ Out)Span(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))D B Keep).
+ split.
* apply Keep;right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* intros c High;apply(fresh_high _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End QcZ8.

Module QbJ7.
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
Import Qkh QcHn QPl QctS QcZ8 Qaf6 QWp Qb9 Qvg Qan Qap QaD Qcf QN.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem Ybe8 x z hp stop:
fresh_output x z hp stop ->Live x ->Yb1 x z bs tx msg fence first /\Live z.
Proof.
intros Out(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga).
destruct(YbZA x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:Ya0 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(Yf1Q x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[exact Res|].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(YpL s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(YpA s x z ev msg Target Fields))).
split.
+ intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After(Rows L Seed)).
+ destruct Layout as(ws & item & L & Work & _ & _ & _ & C & _).
intros w q key K.
exact(Yf1j x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.
End Prefix.
End QbJ7.

Module Qa9H.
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
Import QbL QDj QaV9 QYd QbJ7 QWp QarQ QctR Qvg Qas QT QU Qau Qan Qap Qaj QaD QQ Qa6 Qc2 Qab Qai QL2 QJ Qag Qe4 Qaa QmP QaR QN QkW QoD QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Y8T input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Held z /\C z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns & R & Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
destruct(Yahb input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc2.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:YZ e bs tx msg fence first owns)
by(exact(Yiz en e _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YST e bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk & Bk).
destruct(YgTY input ctxt s0 k sys e y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys ReadSite U P Time Sponge Before After Fr Fit Clear Layout Order K Tk Bk Lx Get0)as(Res & High & Mid).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(hp & old & fresh & warm & Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(YclU start sys y(set_var(strlit "a")result(set_locals(locals en)y))last z main hp ret
M0(Qau.Yad _ _ _ D)Sys Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop & Out).
destruct(Ybe8 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
(proj1(proj2(proj2 Clear)))Fr Fit Sponge Before After start kb Layout y z hp stop Out Mid)as(Keep & End).
split;[exists owns;exact(conj(Keep owns(Res owns Rx))Own)|].
split;[exact End|].
pose proof Live as(((_ & Cell) & _) & _).
destruct(YeK en ev rec(proj1 Cell))as(sp & _ & Low & Cap).
intros q Bound;rewrite HighK by lia;exact(High q Bound).
Qed.
End Qa9H.

Module Qa07.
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
Import QDj QWp QarQ Qa9H Qvg Qas QT QU Qan Qap Qaj QaD QQ Qa6 QOR Qab Qai QJ Qac Qag Qe4 Qaa QaR QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem YenF input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x /\Ya x(strlit "addr")target /\
Held x /\C x /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns & R & Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Y8T input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj High(conj Tail Frame)))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YgR mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
Qed.
End Qa07.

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
Import QUL QRK QT QU Qke QWA QQ QeV Qbp QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Lemma YiqE:YFg=DecCall(strlit "deployable")One(strlit "account_deployable")Ynr gc_t2.
Proof. reflexivity. Qed.

Theorem YbO1(s t:S)r ca:
mapped s ->Ya s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(YFg,s)=(r,t) ->
exists ls z val last,
let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "deployable")val(set_locals(locals s)z)in
reached YFg s(Yh guestFn_account_deployable)en /\
Ya en(strlit "addr")ca /\
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),z) /\
reached YFg s gc_t2 post /\Ya post(strlit "contract_address")ca /\
evaluate(gc_t2,post)=(r,last) /\Yl t=Yl last.
Proof.
intros M Key Flow Bind;rewrite YiqE in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "account_deployable")Ynr b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t2,set_var(strlit "deployable")val(set_locals(locals s)z))=(r,last) /\
Yl t=Yl last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[Ynr extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:Yeu(strlit "account_deployable")=true)by(vm_compute;reflexivity).
exact(Yjh(b,set_locals ls(dec_clock s))(proj1 M)(Yrw s _ Ynr b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End QbX2.

Module QciO.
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
Import QDj Qa5x QPY QZi Qa07 QbX2 QaeS QWp QarQ QKJ Qvg Qas QY QT QU Qke Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YfCy(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\Ya x(strlit "addr")ca /\
Live ev rec(ev+n2w 112)%w x /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit /\reached after_sender post gc_t2 z /\
Ya z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YgK4 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YfN6 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
YfCy post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YenF input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YPc w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QciO.
