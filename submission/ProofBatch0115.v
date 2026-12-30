From Candidate Require Import ProofBatch0084 ProofBatch0062 ProofBatch0086 ProofBatch0094 ProofBatch0054 ProofBatch0000 ProofBatch0035 ProofBatch0080 ProofBatch0001 ProofBatch0045 ProofBatch0055 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0057 ProofBatch0005 ProofBatch0015 ProofBatch0047 ProofBatch0004 ProofBatch0066 ProofBatch0114 ProofBatch0111 ProofBatch0043 ProofBatch0071 ProofBatch0022 ProofBatch0095 ProofBatch0009 ProofBatch0027 ProofBatch0041 ProofBatch0012 ProofBatch0103 ProofBatch0078 ProofBatch0089 ProofBatch0013 ProofBatch0056 ProofBatch0063 ProofBatch0036 ProofBatch0067 ProofBatch0092 ProofBatch0016 ProofBatch0007 ProofBatch0085 ProofBatch0091 ProofBatch0098 ProofBatch0102 ProofBatch0079 ProofBatch0101 ProofBatch0097 ProofBatch0100 ProofBatch0099 ProofBatch0090 ProofBatch0081 ProofBatch0082 ProofBatch0083 ProofBatch0024 ProofBatch0058 ProofBatch0018 ProofBatch0077 ProofBatch0074 ProofBatch0052 ProofBatch0044 ProofBatch0046 ProofBatch0076 ProofBatch0075 ProofBatch0073 ProofBatch0072 ProofBatch0059 ProofBatch0006 ProofBatch0065 ProofBatch0060 ProofBatch0096 ProofBatch0037 ProofBatch0028 ProofBatch0003 ProofBatch0093 ProofBatch0110 ProofBatch0113 ProofBatch0105 ProofBatch0107 ProofBatch0088 ProofBatch0064 ProofBatch0069 ProofBatch0026 ProofBatch0053 ProofBatch0108 ProofBatch0019 ProofBatch0020 ProofBatch0070 ProofBatch0049 ProofBatch0109 ProofBatch0033 ProofBatch0051 ProofBatch0104 ProofBatch0008 ProofBatch0011 ProofBatch0030 ProofBatch0034 ProofBatch0038.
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
From Galette.HOL.src.list.src Require list.

Module Qc4M.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaJf QaBY QCE Qas QT QU Qa4g Qape Qan Qp7 Qaj QaD Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QjY QciB QaIq QT QU Qan Qp7 QZ QaD Qa6 QbS Qai Qcf QJ QaW QN QG Qaz Qaw Qae.

Import Qbz6 Qc4L QaLo QatB Qad7 Qaxx.
Theorem YfVX input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(Key:YdQ en bs tx target)by(left;exact(conj High Fit)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,Yl y=Yl x ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)
by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Ya1F input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr
(proj1 Pre)(YxV head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New & Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj New(YGc head en z bs tab log buf(proj2 Pre)Frame)).
destruct(Ybfg input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(Yf3g en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.

Theorem Ylc7 input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 en ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
Ya0 z ev rec /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Seed LogBuf EndBuf Rows.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(YaJ _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(YbEk input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(YaN _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YfVX input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After Seed LogBuf EndBuf Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qc4M.

Module QckF.
Import Qae QZ QaO Qim.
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
Import Qnr QaB QjY QGw Qbdr Qasz Qas QY QT QU QE7 QcK Qap QaE QQ QbS Qbq Qac QbA Qbs QaG QN Qar QaO QcZ Qhz Qbm.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Import Qbgi QbOE QatB QfR Qad7 Qaxx Qaz Qa1e QaR QZ Qcd Qmy Qaq QlT QnA QbW QNj Qad.
Lemma Yd4z {F}(s t:state 64 F)hp item addr(base limit:word 64):
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YaM s hp item ->
88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n(Yv item) ->
Ycdy s t(Yv item)addr ->
forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Hi R L Gap Cap Ord[E|(en & fin & ret & Start & End & T & K & V & SetCall)]a Lo Up.
- exact(f_equal(fun x:state 64 F=>memory x a)E).
- rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Start:memory en=memory s).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Start;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Start;exact H).
assert(Re:Ybb en hp item)by exact(proj1(YhL s en hp item Start R)).
set(X:=fun b len=>b=base /\len=w2n limit-w2n base).
assert(A:Yat X item).
{ intros b len c n[-> ->]Seg;pose proof(Ytj s hp item c n(proj1 R)Seg).
unfold YS;lia. }
exact(YjU en fin hp item addr(n2w 1)ret Re He Hi Me T K V SetCall base(w2n limit-w2n base)a
L ltac:(lia)ltac:(lia) (proj1(YeZ X item)A _ _(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
Qed.
Lemma Yfsm {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck head region tab buf:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n tx ->w2n buf<=w2n tx ->
Ybx s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Bal Addr C E(_ & _ & Bt & Tk)Gap LogEnd EndBuf(Ord & _)Base(Rt & Old).
destruct(YcIa s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Bal Addr C E _ Rt)as(more & R & Sub).
split;[exact(Yd8 t bs tx msg fence first _ more R Sub)|].
destruct Bal as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(Yd4y s t en z _ _ eq_refl Ft
(YfhR en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as Event.
pose proof Lay as(H & _ & Max & BL & TL & MF & Fst & Limit & _).
pose proof(proj2(proj2 LF))as((fl0 & Rows0) & Links0).
pose proof(Yxf s bs tx hp msg fence first _ ev fl0 a b(proj1(proj2 LF))H Rows0(proj1 Links0)(proj2 Links0))as(_ & _ & _ & _ & Ra & _).
assert(Off:w2n tx<=w2n(Yv a))by(rewrite TA,(proj1 Links);lia).
pose proof(Yd4z s t hp a _ bs tx M H Max Ra Base ltac:(lia)ltac:(lia)Off Event)as W.
intros x A;rewrite W;[exact(Old x A)| |].
all: destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QckF.

Module QdCY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY QYm QavQ QaBY QPb QCE QbOD Qasz Qas QeL QT QU Qke Qm7 Qau Qan Qp7 QZ Qcw Qaj Qm4 QaD Qhk QaV Qbr Qp1 Qeg QQ QbZ Qa6 QbS Qer Qab Qai Qcf QJ QeR Qaa QN QkW QG Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.




Import QatB Qbz6 QckF QbdB QaLo Qaxx Qad7 Qaz QlT Qaq QBl Qac.
Theorem Yd7V input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:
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
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Ybx h msg ->88<=w2n bs ->
let Rows:=band_state head bs tx msg fence first region tab log buf in
(ext=true ->forall en z v aa ak,
reached main sys(Yz7 ext)en ->Y7 en ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->
Rows en ->Ya0 z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Seed Gap Bound Buf Warm Base Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Move:forall x y,Yl y=Yl x ->Rows x ->Rows y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
assert(Operand:forall x y,Yk5 x y ->Rows x ->Rows y).
{ intros x y(G & Dom & Byte & Words);exact(Y2K head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte ltac:(now rewrite G)Words). }
assert(Stack:forall stmt x y fuel out,Yd9(effect_function YcE fuel)stmt=true ->
mapped x ->Ya0 x ev rec ->evaluate(stmt,x)=(out,y) ->YaU out ->Rows x ->Rows y).
{ intros stmt x y fuel out Check Mx St RunX Flow.
destruct(Ysx stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom & _ & Byte & _).
exact(Y2K head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte
(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words). }
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(Operand h t Done Init)|apply(Move l1 t F1)].
pose proof(Operand h u1 Keep1 Init)as Rows1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
pose proof(Operand u1 u2 Keep2 Rows1)as Rows2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(Operand u2 l2 Done Rows2)|apply(Move l3 l2 F3)].
pose proof(Operand u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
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
assert(Warm4:Ybx u4 msg).
{ pose proof(proj1 Init)as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Mf & Fh & _).
change(w2n hp<=scratchStart)in Hi.
refine(YqU h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros x Cell;unfold YA in Cell.
rewrite(proj2(proj2(Ysx chg u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
destruct Keep1 as(_ & _ & _ & W1);destruct Keep2 as(_ & _ & _ & W2);destruct Keep3 as(_ & _ & _ & W3).
rewrite W3,W2,W1 by lia;reflexivity. }
pose proof(Yfsm u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")head region tab buf M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed Gap ltac:(lia)Buf Warm4 Base Rows4)as Rows5.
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
apply(Move last l3 Ft).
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
assert(RowsE:Rows en)by exact(Move u5 en eq_refl Rows5).
assert(HZ:Ya0 z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
destruct(Ya1F input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _
Kp Kb Kaddr(proj1 RowsE) (YxV head en bs tab log buf Seed(proj2 RowsE))Gap Bound Buf)as(New & Frame).
exact(conj New(YGc head en z bs tab log buf(proj2 RowsE)Frame)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next)
(YhF z u6 ev rec eq_refl(proj1 HZ))Tail Lf
(Move z u6 eq_refl(proj2 HZ))).
Qed.
End QdCY.

Module QdCZ.
Import Qc4M.
Import Qac.
Import Qctp QVG Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qctq QavQ QaGY QaVi QCE QT Qan Qp7 QaK Qaj QaD Qp1 QdN QQ Qa6 QbS Qbp Qgf Qab Qai QJ QaW Qaa QN QEZ QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Import QdCY QatB QbdB Qad7 QlT.
Theorem YhF4 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:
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
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call Seed LogBuf EndBuf Warm Base Old.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_ & Dom & ByteEq & Keys & _)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y2K head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Y6d Q Keep main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yab4 input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[|split;[|exact(proj1 Ly)]].
2:{ pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Old)as Ih0.
assert(Wh:Ybx h msg)by(change(Ybx(Yl h)msg);rewrite Eq;exact Warm).
destruct Kind as[->|[->| ->]].
- exact(Yd7V input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- exact(Yd7V input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- refine(Yd7V input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base _ Ih0).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(Ylc7 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' head region tab buf
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Seed LogBuf EndBuf Rows).
}
destruct Kind as[->|[->| ->]].
- exact(YaSX input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YaSX input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YaSX input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YdXI input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End QdCZ.

Module Qc4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import QcKs QbHf QatB Qad7 Qaz QaN.
Import ListNotations.

Import QdCZ QlT.
Theorem YhF5 input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
exact(YhF4 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
Qed.

Theorem YfsT input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Ybx x msg ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
88<=w2n bs ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yafa[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Base Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|[E|Bad]]];[apply Ne;left;auto|apply Ne;right;left;auto|apply Ne;right;right;auto|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaH _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhF5 input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Kind Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(Ybx(Yl en)msg);rewrite Eq;exact Warm.
Qed.
End Qc4N.

Module QbPl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ Q0R Qbnj Qxu QLx QPb QCE QbOD Qasz QoH Qas QeL QY QU Qau Qp7 Qga Qcw QbQ Qaj Qm4 QaD QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac Qag Qbs Qaa QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import Qcf QbdB QatB Qad7 QckF Qaz QlT Qa6 Qap QBl Qaq QeL.
Lemma YbbA {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
Yk5 x y ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf(G & Dom & Byte & Words).
exact(Y2K head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte ltac:(now rewrite G)Words).
Qed.
Lemma YdiW {F} stmt(x y:state 64 F)ev rec fuel out head bs tx msg fence first region tab log buf:
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
Yd9(effect_function YcE fuel)stmt=true ->mapped x ->YG ev ->
Ya0 x ev rec ->evaluate(stmt,x)=(out,y) ->YaU out ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Check Mx Fr St RunX Flow.
destruct(Ysx stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom & _ & Byte & _).
exact(Y2K head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte
(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words).
Qed.
Theorem Yh9w input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx h msg ->88<=w2n bs ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->
band_state head bs tx msg fence first region tab log buf h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\band_state head bs tx msg fence first region tab log buf t /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\band_state head bs tx msg fence first region tab log buf u /\(Ydp h ev ->Yhd h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Seed LogBuf EndBuf Warm0 Base Ord KeyGap Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydp h ev ->Yhd h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Ycjj h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(YbbA head h t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H Rows)|intro Al;exact(Yph h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YbbA head h u3 bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H3 Rows)as Rows3.
assert(G3:Ydp h ev ->Yhd h u3 ev rec)
by(intro Al;exact(Yph h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yd9(effect_function Ytc 2)Ye6=true)by(vm_compute;reflexivity).
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(band_state_frame head l3 t bs tx msg fence first region tab log buf F3(YdiW Ye6 u3 l3 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Ymo h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YFp h u3 l3 ev rec(G3 Al)(YCg Ye6 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(YdiW Ye6 u3 u4 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
assert(Warm4:Ybx u4 msg).
{ pose proof(proj1 Rows)as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Mf & Fh & _).
change(w2n hp<=scratchStart)in Hi.
refine(YqU h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm0).
intros x Cell;unfold YA in Cell.
rewrite(proj2(proj2(Ysx Ye6 u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
exact(proj2(proj2(proj2 H3))x ltac:(lia)). }
pose proof(Yfsm u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")head region tab buf
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed KeyGap ltac:(lia)EndBuf Warm4 Base Rows4)as Rows5.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yph h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YFp h u3 u4 ev rec(G3 Al)(YCg Ye6 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbPl.

Module QdC0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QCE Qah QhS QLI Qp7 QbQ Qxp QaD QQ QbS QjM QJ QaS5 QN QdO QG Qad Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QatB QbdB QbPl Qad7 Qa6 Qni.
Example expand_catalog_frame:List.Forall Ybew Yie.
Proof. repeat(apply Forall_cons;[unfold Ybew;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma Yh9H {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head region tab buf:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Yfs head bs tab ->Yah bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros site Cs Root M(N & (Xx & Res & Ox) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).

intros Seed Ord EndBuf Rows.
refine(Y2K head x t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Dom Be _ Low Rows).
intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed & Ok).
exact(Yao key Ya34 Closed(YcX,u) (proj1 M)Ok _ t Body).
Qed.
End QdC0.

Module QdC1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Q0R QcZw QaVf QaiZ QaTN QciB QaIq Qxu QLx QCE Qas QT QU Qm7 QhS Qan Qp7 Qga QZ QbQ Qaj Qxp QaD QaV QQ Qa6 QbS Qab Qai QJ QaW Qac Qag Qbs Qaa QN Qa04 QG Qet Qaz Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QatB QbdB QbPl Qad7 Qa6 Qni.
Import Qc4M QdC0 QlT.
Theorem Yh94 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx h msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\band_state head bs tx msg fence first region tab log buf t /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2 fb h ev(strlit "warm_after_charge") /\Yy2 fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzS u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\band_state head bs tx msg fence first region tab log buf u /\(Ydp h ev ->Yhd h u ev rec) /\
evaluate(YzS,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Seed LogBuf EndBuf W0 Floor Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(Yh9w input ctxt s0 k YyH h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Root Buf Bh U P Before After Seed LogBuf EndBuf W0 Floor Order KeyGap Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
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
pose proof(Yh9H start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head region tab buf
C Hit M Bx Bf Ba Ent Eval Seed Order EndBuf RowsX)as RowsY.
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
pose proof(YfVX input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After Seed LogBuf EndBuf
(band_state_frame head y en bs tx msg fence first region tab log buf Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(Ya2A input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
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
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(YfT h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(band_state_frame head z u bs tx msg fence first region tab log buf eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QdC1.

Module QdC2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ Q0R Q7K QPb QCE Qom Qasy QeL QT Qon Qbex Qp7 QbQ QaD QaV Qbr Ql3 QQ QbS Qer Qab Qcf Qao QJ Qbv Qag QbA QN QkW Qet Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QatB QbdB QbPl Qad7 Qa6 Qni.
Import Qbnr.
Lemma Yh9m {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r head region tab buf:
Yfs head bs tab ->Yah bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->panSem.code x=Yi ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\Yab z ev /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows Cy(N & J & LF & LH)Buf Span En Body Flow.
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
exact(YbbA head x z bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yak8 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YQG x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma Yiay {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head region tab buf:
Yfs head bs tab ->Yah bs tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->mapped x ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->
Ya0 z ev rec /\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows M B Buf Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\Yab u ev /\band_state head bs tx msg fence first region tab log buf u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & G);exact(conj(Y2J h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yej s t ev E Fp)(YbbA head s t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yh9m u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o head region tab buf Seed Ord EndBuf K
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
+ exact(YdiW copy_pc y z ev rec 3 r head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf CheckPC My Fr St R Lf K).
Qed.
End QdC2.

Module QdC3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY QcZx Qa4j Qa5u Q7K Qbnr QaGY QCE QT Qke Qan Qp7 QaK QaE QbQ Qaj Qm4 QaD QaV Qp1 QdN Qeg QQ Qa6 QbS Qbp Qgf Qab Qai Qcf Qao QJ QaW Qac Qag Qaa QN QG Qet Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Import QatB QbdB QbPl Qad7 Qa6 Qni.
Import QdC1 QdC2 QlT QciD QaGY.
Theorem YiGY input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU h ->Yab h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx h msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf h ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\band_state head bs tx msg fence first region tab log buf y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(Yh94 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yab v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y49 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y6A h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(Yiay u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head region tab buf Seed Order EndBuf Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(YhF last y ev rec(f_equal(@Yx _)Frame)St)(band_state_frame head last y bs tx msg fence first region tab log buf Frame Cl)).
Qed.

Theorem YiG3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:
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
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx s msg ->88<=w2n bs ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Cells Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_ & Dom & ByteEq & Keys & _)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y2K head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Y6d Q Keep main sys s t ev rec 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
pose proof(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_ & Ih).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Rows)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(Yej s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YD(Yl s)child);rewrite <-Eq;exact A. }

assert(Wh:Ybx h msg)by(change(Ybx(Yl h)msg);rewrite Eq;exact W0).
destruct(Yese input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Cells)Run Good)as(Stack & Ry);refine(conj Ry(conj _ Stack)).
destruct(YiGY input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Seed LogBuf EndBuf Wh FloorBs Ch0 Run Good)as(_ & By);exact By.
Qed.
End QdC3.

Module Qc4O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import QcKs QbHf QatB Qad7 Qaz QaN.
Import ListNotations.

Import QdC3 QlT.
Theorem YhGb input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ybx s msg ->88<=w2n bs ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Ready Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
intros Seed LogBuf EndBuf W0 FloorBs.
exact(YiG3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf
D Ready Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows).
Qed.

Theorem YfsU input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Ybx x msg ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yln x ->88<=w2n bs ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yafa[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Fuel Base Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=60))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaH _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhGb input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(Ybx(Yl en)msg);rewrite Eq;exact Warm.
Qed.
End Qc4O.

Module Qc4P.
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
Import list.
Import pan_commonProps.
Import Qtj Qb9 QaLN Qbzj Qas QcA QT Qah Qau QbN8 QaOF QNA Qan Qp7 Qaj QaD QfE QQ Qcs Qab Qai QXN Qao QJ Qcm Qaa QN Qaq QG Qanc QaRN Qamo Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QatB QaLo Qad7 QbOR Qbb Qcq Qbm QZ Qaz QaO QaT QY Qar QcvG.
Theorem Yhc0 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Init Gap EndBuf(Own & Old).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.

split;[exact(YcbZ input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time _ Own)|].
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YH)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YA b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h & os & fs & ws & Lay).

destruct(YxV head s bs outer log buf Init Old)as(Slot & _ & Bt & Tk).
intros a Wd;rewrite <-(Old a Wd).
destruct Wd as[Inside|[-> | -> ]].
- apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YA;lia|lia|lia|lia|lia].
- apply(W bs 80(bs+n2w 32)%w);[left;left;auto| |lia|lia|lia|];
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & Eold).
destruct(Ybg s bs block_rows pre(Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq & ((_ & Q) & _)).
change(Yj s bs 32=Word(Yv q))in Q.
assert(Addr:Yv q=outer)by congruence.
apply(W outer 88(outer+n2w 56)%w).
+ left;right;right;right;right;exists q;split.
* exists h,os,fs,ws;split;[exact Lay|split;[exact Ext|]].
apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq;apply in_elt.
* left;auto.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ lia.
+ lia.
+ lia.
+ rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc4P.

Module QcKu.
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
Import QdV QaA Qf8 QaUw Qa5t Qtj Qbh6 Qb9 Qpa QbeA QaV5 Qas QY QT QU QlY Qp7 QaD QQ Qa6 Qsk Qac Qh5 QN Qar Qaz QHF QaO Qad Qbm QaT Qcd.
Import Q84 QbeH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QcvG QaLo Qa1e Qad7 Qaxx QDM QfR QatB QgA Qaq QZ.
Import QbKg.
Theorem Yhbp {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result outer region:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Ygi s bs key ->
G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Ready Before Rows K Run Init Gap EndBuf(Rx & Old).
set(X:=band_owns region bs buf)in *.
split.
{ exact(YeWZ head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result M After Ready Before Rows K Run X Rx). }
assert(Seed:Yfs s bs outer)by exact(YxV head s bs outer log buf Init Old).
intros x A0;rewrite <-(Old x A0).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YhY s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(YcxC s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YhL s en h r Entry Row)Q)). }
assert(Band:O(YE bs)(Yc5(YE bs)(YBB buf)))by(right;right;split;reflexivity).
assert(Se:Yfs en bs outer)by(change(Yfs(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(YdFH en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YaaE en O tab key TargetE)T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YA,Yc5;rewrite YaTo by lia;lia.
- apply(Keep _ _ _ BsR);unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.

Theorem Ylmx {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L outer region:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Yah bs tx ->
G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Order Before Rows K Run Init Gap EndBuf(Rx & Old).
set(X:=band_owns region bs buf)in *.
split.
{ exact(YdZH head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L M After Order Before Rows K Run X Rx). }
assert(Seed:Yfs s bs outer)by exact(YxV head s bs outer log buf Init Old).
intros x A0;rewrite <-(Old x A0).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YhY s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YaLm en O tab key).
{ exact(YcbV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
assert(Band:O(YE bs)(Yc5(YE bs)(YBB buf)))by(right;right;split;reflexivity).
assert(Se:Yfs en bs outer)by(change(Yfs(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(YdFH en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body Se)as(Keep & Root).
destruct Seed as(_ & _ & Bt & Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YA,Yc5;rewrite YaTo by lia;lia.
- apply(Keep _ _ _ BsR);unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
End QcKu.

Module Qc4Q.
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
Import list.
Import QayB Qamw QJf QjB QaLP QaAn Qtj Qb9 Qpa QCE QbOv QaWS QaGd QbeA QbKg QahW QaQ8 Qas QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qan Qp7 Qij QaD QQ Qa6 Qsk Q0P Qac QN Qa3 Qaz Qby QDy Qav.
Import Q84.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QcKu QatB QaLo Qa1e Qad7 Qaxx QZ.
Theorem Ylm5 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb outer region:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n YF<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
Yfs head bs outer ->w2n log<=w2n buf ->
band_state head bs tx msg fence first region outer log buf c ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
band_state head bs tx msg fence first region outer log buf mid /\
Ya mid(strlit "addr")addr /\Ygi mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound(Own & Old).
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Yb1 c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
refine(YJG c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0
(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
assert(I:band_state head bs tx msg fence first region outer log buf x1).
{ split;[exact(Pre _ Own)|].
intros a W;change(memory z1 a=memory head a).
rewrite(U1 a);[exact(Old a W)|].
destruct Init as(_ & _ & Bt & Tk).
destruct W as[In|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Ylmx head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items outer region
Mx After Order Gx _(YaS _ _ _)Mark Init Gap Bound I).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).

- split.
+ destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
+ split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Key))as Kz.
exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yhx z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
* pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
* refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qc4Q.

Module QcvI.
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
Import list.
Import QJf QjB Qtj Qb9 Qpa QCE Qbt4 Q8u QaWS QbKg Qc0C QahW Qa4i QbOR Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn Qac Qaa QN Qa3 QG Qaz QaUy Qby QdZ.
Import Q84 QbeH QbeG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import Qc4P Qc4Q QcKu QatB Qad7.
Theorem Yf3m input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ygi c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Ylm5 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound Live)as(mid & last & L & End & Close & Prefix & A & Km & Cm & Gm & Rm).
refine(band_state_frame head last t bs tx msg fence first region outer log buf Close _).
pose proof(Yac _ _ _ _ L)as Reached.
destruct(Yaey Yfg c mid last addr v Reached(proj1(path_mapped _ _ _ _ M Reached))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(band_state_frame head mid last bs tx msg fence first region outer log buf Frame Prefix).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(YaJM head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx mid mark bs addr Entry Km)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(Yhbp head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region
(path_mapped _ _ _ _ M AtMark)After(Yhx mid mark bs addr Entry Km)Gk Rk K Write Init Gap Bound
(band_state_frame head mid mark bs tx msg fence first region outer log buf Entry Prefix))as Updated.
refine(band_state_frame head done_ last bs tx msg fence first region outer log buf Exit _).
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yhx mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhc0 input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+ destruct Order;lia.
+ apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End QcvI.

Module QdC4.
Import Qcs Qdj Qar QaLN.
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
Import list.
Import pan_commonProps.
Import QJf QjB Qtj Qb9 Qpa QbGA Qbwx QCE Q8u Qct7 Qiw Qas QY QT Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Import Qan5 Qb91 QU.
Import Q84 QbTf QbGP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QatB QbdB QcvI Qad7 QZ.
Theorem Yld4 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf t /\G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ybw5 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(Ya9N h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(YbQi h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(YaRR x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.

exact(Yf3m input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
exact(Yb7T input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End QdC4.

Module Qc4R.
Import QxD.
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
Import list.
Import QaA QayB QaLP QaAn Qtj Qb9 Qpa QCE QaGd QaCK Qas QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qp7 Qap QaD QD8 QQ Qa6 Qgr Qat QaC Qac QbA Qh5 QaG QN Qar Qaz Qby QDy QaO Qsz Qa4 Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Import QckF QatB QbzI Qbgi Qad7 QZ.
Lemma YhcU {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v outer region:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run Init Bound EndBuf(Own & Old).
split;[exact(Yblv head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run _ Own)|].
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
change(Yj e msg 160=Word(Yv b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }

assert(Event:Ycdy e u2(Yv b)(YE bs)).
{ right;exists e,u2,v2;exact(conj eq_refl(conj eq_refl(conj T(conj K(conj V Run2))))). }
assert(High:w2n tx<=w2n(Yv b)).
{ destruct WarmOrder as(A & B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yv b))in B;lia. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(Yd4z e u2 hp b _ bs tx Me Hp Lim Tb2 ltac:(lia)ltac:(lia)ltac:(lia)High Event)as W.
destruct Init as(_ & _ & Bt & Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Final:memory(YcP c u1(strlit "k"))=memory u2).
rewrite W;[change(memory z1 x=memory head x);rewrite(U1 x);[exact(Old x A0)|]| |].
all: destruct A0 as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc4R.

Module QdC5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QayB QPb Qtj Qb9 QaAD Qpa QaUx QaA7 QCE Qaqw QbzI Qas QT Qa2 QsA Qt5 Qy3 Qp7 QZ Qap Qij QaD QdN QQ Qa6 Qbc Qab QhY Qao QJ QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qc4R QatB Qad7 QZ.
Theorem Ylel {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YGd f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
G x ->R x ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf y.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx Init Bound EndBuf Live.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold YGd in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).

exact(YhcU head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v outer region ltac:(lia)Mx Fr Ex Sx(Yh5 x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Init Bound EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW9 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
destruct(YI8 c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).

destruct Live as(Own & Old).
split.
- refine(YJG x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ _ Own).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
- pose proof RM as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
destruct Init as(_ & _ & Bt & Tk).
intros u A;rewrite <-(Old u A).
destruct W as[Heap|[Key|Block]];[apply Heap|apply Key|apply Block].
all: destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdC5.

Module QdC6.
Import Qcs Qdj Qar QaLN.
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
Import list.
Import pan_commonProps.
Import panLang.
Import Qh9 Qd6 Qbe QayB QjB QaLP Qxu QEj QPb QaVh Qtj Qb9 QaUx Qbez QcsU Qc0D QaIr QbGA Qb3E QCE Q8u Qaqw Qa9C Qiw Qas QY QT Qa2 Qan Qp7 Qap QaD QaV QdN QQ QbZ Qa6 QEi QeV Qsk Qv3 Qab Qai Qd7 QJ Qcn Qag QaS5 Qaa QmP QN Qa3 QG QBl Qaz Qby Qad QdZ Qae.
Import Qan5 Qjf.
Import Q84 QbTf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Import QatB QbdB QcvI Qad7 QZ.
Import QdC4 QdC5.
Theorem YldO input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->YhM h ev rec ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf h ->band_state head bs tx msg fence first region outer log buf t /\R t /\Ydo h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Init LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>band_state head bs tx msg fence first region outer log buf y).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx & Gx & Rx).
split.
{ refine(Y2K head x y bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ _ Hx).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:Yk5 x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(YZa(Yh guestFn_op_sload)h Q Move YLG _ M sload_checked r t
(conj IH(conj Gh Rh))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX & Gx & Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
split.
{ refine(Y2K head x z bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ LowW LiveX).
intros name In;apply Keys;apply in_or_app;now right. }
split.
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbP 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(Yb7W head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Own & Old);split.
+ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ _ Own).
intros u _ I _;exact(Words u I).
+ destruct Init as(_ & _ & Bt & Tk).
intros u A;rewrite <-(Old u A);apply Words.
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply bool_decide_spec in Ch.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Yld4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v outer region D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)Init LBuf EndBuf LiveX)as(Keep & Rest).
exact(conj Keep Rest).
+ assert(Allowed:YGd f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YcxJ head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
exact(Ylel head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx Init LBuf EndBuf LiveX).
Qed.
End QdC6.

Module Qc4S.
Import QaQ5 Q8L Qlj.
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
Import QaRQ QJf QjB QEj Qtj QCm Qb9 Qpa QaGY QaKE Qc0E QcsV QbGA QCE Q8u QaTb QaS8 QaSw QaS7 Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QdN QQ Qsk Qv3 Q0P Qab Qai Qcf Qaf Qc1 QJ QaW Qcn Qag Qaa Q6C QN Qa3 QdO QG Qaz Qby Qad QdZ.
Import Qan5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QatB QbdB QcvI Qad7 QZ.
Import QdC6 Q84.
Theorem YldX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->(YKG start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygi s bs target ->
Yba start ws ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->YjX pl bs msg cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run OuterInit LBuf EndBuf IH.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(YjS input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YzO pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=band_state head bs tx msg fence first region outer log buf).
assert(KeepBand:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_ & Dom & ByteEq & Keys & _)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region outer log buf F Start).
- exact(Y2K head x y bs tx msg fence first region outer log buf OuterInit(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Y6d Q KeepBand main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run))).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Ya9M start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YcBL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Ya2J _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YldO input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r outer region D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End OuterInit LBuf EndBuf(band_state_frame head s h bs tx msg fence first region outer log buf Eq IH))
as(Reserve & Ry & Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
exact Reserve.
Qed.
End Qc4S.

Module Qc4T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi7 BBCopy Qan5 QEj Qpx Q8N Qave QaBZ QanK QblK QbwJ Qto QbGJ Qci4 Qbt9 Qcao Qvg Qa4l Quw Qas QT Qau QR6 Qan QcK QaK QZ QaE Qaj QaD Qpb QQ QlT Qbp Qai QJ QN QG Qaz Qeu QdZ.
Import QaeS Q4v Q84 QcHO QbTg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Import Qpa Qc4S QatB Qad7 QbHf Qtj QaN.
Theorem YldQ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->w2n(YE bs)+64<=w2n log ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n log+YH<=w2n tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low After Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct Layout as(ws & cache & items & Work & _ & _ & Loc & Prefix & Sep & Rows).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))
as(cm & target & Ptr & Cell & Slot & Account).
exact(YldX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak ws kb cache items cm target tab region D M Base Root Site Time U P Sponge Nib HeadPath(or_intror Kpl)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep Loc Rows G Fetch Call).
Qed.
Import ListNotations.
Theorem Yfs1 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
Yek bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yln x ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yafa[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=84))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaH _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YldQ input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low After Key Kpl PL
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End Qc4T.

Module Qc4U.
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
Import QY QT Qah QU QRN QeO Qel Qce QaK QZ QbF Qap QaE QaV QQ Qbp QaH Qcf QJ Qac QiU QN QEZ Qatl Qay QhH.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.


Import Qni QatB Qad7 QbdB Qaz.
Lemma Yg7l {F} (op:N) (Kind:List.In op Yapf)main(start a out:state 64 F)ev rec head bs tx msg fence first region tab log buf:
Ya0 a ev rec ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n rec ->Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
let I:=band_state head bs tx msg fence first region tab log buf in
let Q:=fun y:state 64 F=>I y /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y in
(forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->
I y) ->
evaluate(Yz,a)=(None,out) ->I out.
Proof.
intros Live Site Fetch M Fe Gap Low Seed Order EndBuf I Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf SF W)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(band_state_frame head z(set_locals(locals a)z)bs tx msg fence first region tab log buf eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.

destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(band_state_frame head u out bs tx msg fence first region tab log buf End _).
exact(Y2K head entry u bs tx msg fence first region tab log buf Seed Order EndBuf Dom Byte Keys(fun addr H0=>Words addr ltac:(lia)) (band_state_frame head z entry bs tx msg fence first region tab log buf eq_refl Qz)).
Qed.
End Qc4U.

Module QdC7.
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
Import list.
Import pan_commonProps.
Import QJf QjB Qa24 QK8 Qtj Q84 QbeH QbeG Qpa QCE Q8u QcvC QbOR QcKj Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qab Qai QXN QfO QJ Qcn Qac Qaa QN Qar QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(Yh guestFn_get_storage_original).
Import Qc4P Qc4Q QcKu QatB Qad7.
Theorem YjWn input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ygi c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf c ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(band_state_frame head c t bs tx msg fence first region outer log buf Frame Live).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YaJM head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(Yhbp head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region
(path_mapped _ _ _ _ M AtMark)After(Yhx c mark bs addr Entry Key)Gk Rk K Write Init Gap Bound
(band_state_frame head c mark bs tx msg fence first region outer log buf Entry Live))as Updated.
refine(band_state_frame head done_ t bs tx msg fence first region outer log buf Exit _).
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yhx c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhc0 input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+ destruct Order;lia.
+ apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End QdC7.

Module QdC8.
Import QaQ5.
Import Qcs Qdj Qar QaLN.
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
Import list.
Import QJf QjB QcKk Qh0 Qan5 Qc4w QvN QK8 Qtj Q84 QbzJ Qbgn QbGP Qpa Q8L Qatz QaBW QaYO Qcix QCE Q8u Qiw Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qab Qai Qao QJ Qcn Qac Qaa QaR QN Qar Qa3 QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QatB QbdB QcvI Qad7 QZ.
Import QdC7.
Theorem Yloz input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->(G t /\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YasT head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ybjf input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- exact(YjWn input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
Qed.
Theorem Ylob input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
Ygi x bs target ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfs head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf x ->
(G t /\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YasT head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ybjf input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low
(Yhx u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YbNd input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yhx u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(Yhx x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Yb7T input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yhx z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YzO pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
exact(Yf3m input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb outer region D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yhx z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
Qed.
End QdC8.

Module QdC9.
Import QaQ5.
Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import QjB QaLP QhC Qh0 Qan5 QbOW QaAn QK8 Qtj QaJW QblN QaCo Q84 QbzK Qbgn Qb9 Qpa Qa63 QbYe Qbez Q8L Qatz QaBX QaFS QaCn QCE Q8u QcKi QcuS Qc4x QcI4 Qas QY QT QsA Qce Qt5 Qan Qp7 Qap Qij Qnl QaD QaV QBT QdN QQ Qa6 Qab Qai Qao QJ Qcn Qaa QaR QN Qaq Qar Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Import Qc4R QdC8 QatB Qad7 Qaxx QZ.
Theorem YlnY sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(Yb4 h bs tx msg fence first target \/YcL bs target) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->

YZ h bs tx msg fence first sel ->Yat sel cache ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf h ->
G h ->R h items ->
let Live:=fun u=>G u /\YnO origin u bs tx msg /\YnR head u bs tab log buf /\YYk h u bs pl rows n bo arr tx log builder msg fence first in
YnO origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->YJ site(strlit "set_storage")args ->
Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init LBuf EndBuf(Start & Old)Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0 & _ & _ & _ & _ & _ & Hi0 & _ & TF0 & FM0 & MF0 & FH0 & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Range:forall ptr,Yb7d bs tab log buf ptr ->
w2n bs<=w2n ptr /\w2n ptr+8<=w2n tx /\
(w2n ptr+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n ptr)).
{ intros ptr A0;destruct Init as(_ & _ & Bt & Tk).
destruct A0 as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt top0);lia);lia. }
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t).
2:{ destruct Done as(Gt & _ & Bt & Pt);exact(conj(Pt(RM t Gt)_ Start)Bt). }
refine(Yapj h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj Old(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx & Ix & Mem & Pre).
pose proof(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:YnR head y bs tab log buf).
{ intros loc A0;destruct(Range loc A0)as(Lx & Hx & Side).
rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact(Mem loc A0). }
refine(conj Gy(conj _(conj My(YcvC h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy)
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx & Ix & Mem & Pre)En Body Bound.
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- exact(Ydt9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y34 origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YbNa x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ intros loc A0;destruct(Range loc A0)as(Lx & Hx & Side);rewrite <-(Mem loc A0);destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yuj ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;lia. }
refine(YbL1 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(YcAj head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(YaQL head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YdUe origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML Order(RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(Yfbq sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low Ge
(YcK x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
pose proof(YhcU head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v tab region ltac:(lia)Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low Ge
(YcK x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body Init LBuf EndBuf(band_state_frame head x e bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_ Start)Mem)))as BandWarm.
assert(Next:Ykz x z bs tx msg fence first sel)
by exact(YhT x e z bs tx msg fence first sel(YnN x e bs tx msg fence first sel eq_refl)Wp).
split.
{ exact(proj2 BandWarm). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+ destruct(Ybw4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(Yloz input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_ & NextBand).
destruct(YfbB origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
* exact(proj2 NextBand).
* intros _;exact(YeA h x z bs tx msg fence first(Pre Rx)Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Ygi x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YkJ x bs tx msg fence first target(Yb2 h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Yb2W x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(Yhda sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_ & Next).
destruct(Ylob input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_ & NextBand).
destruct(Yfbw origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz(conj _ _))).
* exact(proj2 NextBand).
* intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+ exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End QdC9.

Module QcKv.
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
Import QaA QK8 Qb9 QVU QT QU Qan Qaj QMX QQ QbZ Qsk Qn5 QTy Qab Qai QJ Qh5 Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QbHe Qbz6 Qa1e QaLo QatB Qad7 Qaxx Qaz QgA QZ.
Theorem optional_band input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first head region outer buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,((account_key_phase true s tx key /\YeJ s bs key) \/
(YeR s tx 8 20 key /\YeR s bs 72 20 key)) ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM Init Gap L B0(RX & Old).
set(X:=band_owns region bs buf)in *.
pose proof(YxV head s bs outer log buf Init Old)as Seed.
assert(G:w2n(YE bs)+64<=w2n tx)by lia.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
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
assert(W0: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\Yfs u bs outer)).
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
exact(YdVT en last bs outer tx msg fence first hp O Ro H G Keep Fz). }
assert(Result:YZ t bs tx msg fence first O /\Yfs t bs outer /\frozen O bs s t).
{ destruct Kind as[(Kp & Kb)|(Kp & Kb)].
- destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(_ & Own & Keep).
exact(conj Own(conj(proj2(proj2(Yg26 _ s s t outer key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables Seed BsR TxR MsgR Kp Kb Ka W0 Run)))Keep)).
- refine(proj2(YgT3 outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR s
_ s s t key ret Ms(reached_root _ _)RM Kp Kb Ka Run _(conj Tables(conj Seed(fun a _=>eq_refl))))).
intros x y v Hit R Read(T & A & Y).
destruct(W0 x y v Hit(conj R(conj T A))Read)as(Ry & Ty & Ay).
exact(conj Ry(conj Ty(conj Ay(proj2(proj2(W x y v Hit(conj R(conj T Y))Read)))))). }
destruct Result as(Own & (_ & Final & _) & Fz).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
refine(YGc head s t bs outer log buf Old _).
pose proof Seed as(Name & Root & Bt & Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc5(YE bs)(YBB buf)).
split;[right;right;auto|unfold YA,Yc5;rewrite YaTo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcKv.

Module QdDa.

Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import QhC QbDh QbS3 QaAn Qba7 QK8 Qtj Qb9 Qpa QaOG QCE QaC7 Qas QT QU Qan Qp7 QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ QeR Qac Qaa QN QG QCw QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Import QatB QcKv Qad7 Qaz.
Theorem YlhG input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx target ->YeJ s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\band_state head bs tx msg fence first region tab log buf en /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YbnT input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target(or_introl(conj(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)))Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem YidF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yb4 s bs tx msg fence first target ->YbS s bs tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\band_state head bs tx msg fence first region tab log buf en /\Yb1 s en bs tx msg fence first /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya1 s account bs tx msg fence first Entry)as Pre.
destruct(YkJ account bs tx msg fence first target
(Yb2 s account bs tx msg fence first target Pre Created)
(YdD s account bs tx Entry Ix))as(Phase & Block).
destruct(Yb86 input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target(or_intror(conj Phase Block))Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Saved:Ykz s after bs tx msg fence first(fun _ _=>False)).
{ apply(YhT s account after bs tx msg fence first(fun _ _=>False) (YnN s account bs tx msg fence first(fun _ _=>False)Entry)).
exact(Yb87(fun _ _=>False)input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
split;[exact(YeA s after x bs tx msg fence first(fun X R0=>proj1(Saved X R0)) (Ya1 after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End QdDa.

Module QdDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QU QJB QLb Qp7 QaD QaWM QQ QbW QaG QaR QN Qaq Qar QCw Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Import QmP QNj Qad7 Qaxx Qaz QZ.
Import ListNotations.

 
Theorem Yg3n {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count target ret tab buf:
mapped s ->
YEU s tx floor log kb address lo items hp outer registry count ->
Yfs s bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=lo ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
YnR s t bs tab log buf.
Proof.
intros M(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & Floor & Cover & Choice)
(_ & _ & Bt & Tk)Low Gap After EndBuf Lower Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
assert(OH:w2n(Yv outer)<=w2n hp).
{ pose proof(YOw s hp outer(Yv outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YH):word 64)).
assert(Post:w2n post=w2n log+YH)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log /\len=YH) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=YH)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybb s hp r ->w2n tx<=w2n(Yv r) ->YcS s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(Ytj s hp r c n R Seg).
unfold YS;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YS b len log YH ->YA b len a ->memory t a=memory s a).
{ destruct Choice as[Miss|(r & I & W & Pair)].
- assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(YcsM s t hp log outer target kb ret X[]
M H Base Al Fit J Cap Ro Q Table Addr(Group outer(proj1 Ro)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))K Miss Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(Each r I)as(Tr & Earlier & _).
pose proof(Floor(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as Hi.
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret X[]M H Fit J Cap Tr Q Pair K
(Group r(proj1 Tr)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YS;lia|unfold YA;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YS;lia|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YS;lia|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QdDb.

Module QdDc.

Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import QhC Qcjb Qc4u Qtj Qb4i QbOK Qas QT QU Qan Qp7 Qnl QaD QQ Qsk Qn5 Qai QJ QeR QaR QN Qaq Qar QG QaO QaT QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QdDa QdDb QatB QaLo Qad7 Qaxx Qaz.
Theorem Yk8E input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->YcL bs target ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->

w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf y ->YnR head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
assert(Keys:account_key_phase true y tx target /\YeJ y bs target).
{ destruct Position as[Early|Hi].
- exact(YaCh y bs pl rows n bo arr tx log builder msg fence first target
(Ypw y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(YlhG input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(YcWL head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof Save as(RX & Words).
pose proof RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YGc head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yg3n en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected
(YxV head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>Query)Update a0 W).
Qed.

Theorem Yie0 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->Yb4 y bs tx msg fence first target ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->

w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf y ->YnR head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
destruct(YidF input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)
as(en & fin & hp & outer & registry & count & _ & Save & Keep & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(Yajc en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer
(Yb2 y en bs tx msg fence first target Keep Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl
(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof Save as(RX & Words).
pose proof RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YGc head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yg3n en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected
(YxV head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update a0 W).
Qed.
End QdDc.

Module QdDd.
Import Qcs Qdj.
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
Import list.
Import pan_commonProps.
Import QjB QhC QcI5 QbDh QbDi Qh0 QcI3 Qan5 QbOW QaAn Qtj QaCo Q84 Qb9 Qpa Qct9 Qc4v Q8L QaGe QaBG QCE Q8u Qc4y Quw Qiw Qas QY QT Qan Qp7 Qap Qnl QaD QaV QdN QQ Qa6 Qab Qai QJ Qcn QeR Qaa QaG QaR QN Qaq Qar Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Import QdC9 QdDc QatB Qad7 Qaxx.
Theorem YlhI sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(Yb4 h bs tx msg fence first target \/YcL bs target) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
YfO h tx ->
YZ h bs tx msg fence first sel ->Yat sel cache ->
lo<=w2n stop ->
Yfs head bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf h ->
G h ->R h items ->
YnO origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Packet Init Room EndBuf Initial Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YlnY sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init ltac:(lia)EndBuf Initial Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx & Pins & Mem & Pre)En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YTt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ya3m input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(YcWM input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCn y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdD x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\YnO origin z bs tx msg /\
(Yak z bs pl rows n bo arr tx log builder msg fence first ->Yb1 y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(Ydpm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YekI origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YeGF origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(YdWD input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz(conj _ _))).
{ pose proof(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_(proj1 Initial))Mem))as Y.
destruct Position as[Position|Pos].
- exact(Yie0 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y).
- exact(Yk8E input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y). }
intro Rt;refine(YeA h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeA x y z bs tx msg fence first(Ya1 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QdDd.

Module QdDe.
Import Qlj.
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
Import list.
Import pan_commonProps.
Import QJf QjB QGw QhC QaEI Qh0 QEj QvN Qtj QaCo Qazm Q84 QeD Qb9 Qpa Q8L QCE Q8u Qc4z Quw Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan Qp7 QaK QZ Qap QuH Qnl QaD Qhk QacC QdN QQ Qab Qai Qaf Qc1 QJ QaW Qcn Qag Qaa Q6C QaR QN Qaq Qar Qa3 QG Qaz Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Import QfR Qc4U QatB QdDd Qad7 Qb9.
Theorem YlhO ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb tab region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first s ev ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n tx+72<=w2n address ->YfO s tx ->w2n msg+176<=lo ->YI3 s bs tx msg ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yba start ws ->w2n pl+64<=w2n ws ->
Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
lo<=w2n stop ->
Yfs head bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Packet Seed Room EndBuf Initial Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
destruct HeadPath as(phead & AtHead).
pose proof(YjS input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(Ycz s ev rec(proj1 Live))as Lrec.
set(sel:=fun(_:word 64) (_:N)=>False).
assert(Own:YZ s bs tx msg fence first sel).
{ exact(Yd8 s bs tx msg fence first sel _(proj1 Initial) (fun _ _ H0=>False_rect _ H0)). }
refine(Yg7l 85(or_introl eq_refl)main sys s t ev rec head bs tx msg fence first region tab log buf(proj1(proj1 Live))Path Fetch Ms Fr Gap Lrec Seed(proj2 Order)EndBuf _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hm:YfO h tx)by(exact(proj2(Ygl s h tx msg Eq)Marks)).
assert(Mode:Yb4 h bs tx msg fence first target \/Qnl.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yb2 s h bs tx msg fence first target(Ya1 s h bs tx msg fence first Eq)Created). }
exact(YlhI sel s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r tab region D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep Mode PW(YnS s h ws bs Eq Placed)Location Hm
(Ya1 s h bs tx msg fence first Eq sel Own)ltac:(intros ? ? ? ? H0;contradiction)Packet Seed Room EndBuf(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)
(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End QdDe.

Module Qc4V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi7 BBCopy Qan5 QEj Qpx Q8N Qave QaBZ QanK QblK QbwJ Qto QbGJ Qci4 Qbt9 Qcao Qvg Qa4l Quw Qas QT Qau QR6 Qan QcK QaK QZ QaE Qaj QaD Qpb QQ QlT Qbp Qai QJ QN QG Qaz Qeu QdZ.
Import QaeS Q4v Q84 QcHO QbTg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Import Qpa Qc4S QatB Qad7 QbHf Qtj QaN.
Import QdDe Qafz.
Theorem YlhJ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->w2n(YE bs)+64<=w2n log ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n log+YH<=w2n tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->Yfs head bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout
(((B & Xs) & Chain) & _)
Joint Fetch Call Saved.
pose proof(YPm s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
intros Seed Room EndBuf Initial.
exact(YlhO ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region
D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L(proj1 Ix) (proj1 Saved ev Ev)G KeyGap After O BA Low Older
(proj1(proj2 Saved))Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem Yfs2 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
Yek bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yln x ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
Yafa[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaH _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YlhJ input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low Older Above Len After Key Kpl PL
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End Qc4V.

Module QdDf.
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
Import QjY Qaht QaCM Qamx Qas QY QT QU QcK QZ QaD QQ QbS Qab Qbq Qao QJ QbW QnA QN Qaq Qar Qa3 QbTl Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Import QbA QOR Qaz QckF QaG QaA QZ QatB Qa1e Qad7 QbOE QfR Qbgi QlT QX0 QaR.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YmK o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YitS head region tab(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->Ybx x msg ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low(Ord & _) (_ & _ & Bt & Tk)Gap EndBuf(Own & Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).

set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/YR bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:YZ y bs tx msg fence first O).
{ exact(Yp6 y bs tx msg fence first X _(YgR x y bs tx msg fence first X eq_refl Own)RM). }
split.
- refine(Yd8 z bs tx msg fence first X O _(fun ptr size I=>or_introl I)).
refine(YfhM y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)_ _ _ RO).
+ right;left;left;left;split;reflexivity.
+ right;left;right;split;reflexivity.
+ right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(Yv a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(Y8(memory y)msg 152))in Ord;lia. }
pose proof(Yd4z y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia)ltac:(lia)Above
(YbAW y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all: destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End QdDf.

Module QdDg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QaCJ QhC Qa9L QazL QaZ8 QaBY Qf3 QJ3 QeD Qb9 QbGS QbOV Qvg Qiw Qas QT QU Qan Qaj QaD Qhk QQ Qa6 Qab Qai Qao QJ Qac Qaa QN Qa3 QG.
Import Qaht.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import QbHe Qbz6 QaLo QatB Qad7 Qaxx Qaz QaG QfY.
Theorem YisT input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->Ycx bs tx msg fence first o ev ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(Y8K input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.

pose proof(Ycd x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own & Pre).
pose proof(YxV head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:YdQ y bs tx key).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(YfL y bs tx key(proj2(proj2 I))Mode)as(Kp & Kb).
destruct(Ya1F input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(YGc head y z bs tab log buf Pre Post)).
- destruct(YkJ y bs tx msg fence first key
(Yb2 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx & Bl).
destruct(YbjP input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz & Post).
exact(conj Rz(YGc head y z bs tab log buf Pre Post)).
Qed.
End QdDg.

Module Qc4W.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe QjY Qa9L QazL QaCM Qf3 QctV Qbdq Qvg Qiw Qas QT QU Qan QZ Qaj QaD Qhk QQ QbS Qab Qai Qao QJ QaW Qaa QN Qa3 QG Qae.
Import Qaht.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import QfY QcKv QatB QbPl Qad7 Qaz Qf8 QaG.
Theorem Yfpc input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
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
pose proof(YaN _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl
(Ycd en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)Seed Gap LBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(YbbA head y _ bs tx msg fence first region tab log buf Seed ltac:(lia)EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem Yisw input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yfpc input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Seed Gap LBuf EndBuf(Ycd x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)
(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)Run).
Qed.
End Qc4W.

Module QdDh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qamw QjB QPb QaGd QY QT QaQ9 QaqP QU Qax Qdl Qp7 Qbjx QaD QQ Qa6 Qdc QeV Qd7 Qaf Qao Qaq6 QJ Qblz Qag QN QdY Qaz QaZ4 Qby Qam QAy.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation Yxy := (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaE clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.


Import Qab Qmy QmP QZ QaO Qim QQ3 QaG Qbm QbW Qar QaT Qad7 Qaxx QNj QwO Qaq QaA Qad.
Theorem Yh3Z {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first root buf:
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->
reached clear_storage en YHn caller ->
YnR en caller bs root log buf.
Proof.
intros Map(Ready & Reads & Floor & Linked)Order Key High After(_ & _ & Bt & Tk)Low EndBuf At.
set(P:=fun s=>YnR en s bs root log buf).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,Yb7d bs root log buf a ->w2n bs<=w2n a /\w2n a+8<=w2n tx /\
(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a)).
{ intros a[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YHn=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(YavQ clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YHn caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(Ydf _(@YbP F 10)p Good s t r
(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(@YbP F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcG s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YR3 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(Yeb s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en z tx(proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
pose proof(YbcF en s p xs(YE bs)ls rt
(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first spec tab(proj1 Tz)Member Field)
as(hp & row & H & Hi & Id & _ & R & _).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(YOw z hp row(Yv row)88 R(or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs /\len=w2n tx-w2n bs).
assert(A:Yat X row).
{ intros b len c n0[-> ->]Seg;pose proof(Ytj z hp row c n0 R Seg).
unfold YS;lia. }
intros a B;destruct(Range a B)as(L & U & _).
refine(eq_trans _(Live a B)).
exact(YjU z t hp row(YE bs) (n2w 1)ret R H Hi(path_mapped _ _ _ _ Map Entered)T Arg V Run bs(w2n tx-w2n bs)a
Low ltac:(lia)ltac:(lia) (proj1(YeZ X row)A _ _(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcG s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en Yxy z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yxy
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjn z t(YE bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End QdDh.

Module QdDi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QJu QcGN Qbcj Qad7 Qaxx QT QNj QU QZ QaD QQ QJ QaG QmP QN Qaq Qar Qaz Qad Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Import ListNotations.

Theorem Yger {F}(s t:state 64 F)bs(tx:word 64)log hp target key ret tab buf:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->
Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")key ->
Yfs s bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Yv target) ->
((exists val,YyN s hp target key /\Ya s(strlit "value")val /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(exists root start n,mapped start /\reached root start(Yh guestFn_jdel)s /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
YnR s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K(_ & _ & Bt & Tk)Low Gap After EndBuf Upper Run.
assert(OH:w2n(Yv target)<=w2n hp).
{ pose proof(YOw s hp target(Yv target)88(proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YH):word 64)).
assert(Post:w2n post=w2n log+YH)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log /\len=YH) \/(b=bs /\len=w2n log-w2n bs) \/ (b=post /\len=w2n buf-w2n post)).
assert(Size:24<=YH)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybb s hp r ->w2n tx<=w2n(Yv r) ->YcS s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(Ytj s hp r c n R Seg).
unfold YS;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YS b len log YH ->YA b len a ->memory t a=memory s a).
{ destruct Run as[(val & Q & V & Run)|(root & start & n & Ms & At & N & Run)].
- destruct(YgpP s t hp log target key val ret X[]M H Fit J Cap Tr Q T K V
(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Save & _);exact Save.
- destruct(YeCv root start s t hp log target key n ret X[]Ms At H Fit J Cap N Tr T K
(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)
as(_ & _ & _ & _ & Save);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YS;lia|unfold YA;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YS;lia|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YS;lia|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QdDi.

Module Qc4X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QdDi QhC Qad7 Qaxx QeD QY QT QDp QCT QU Qp7 QaD QQ Qab QJ QbW QrC Qaa QN Qar QG Qaz QaO Qeu Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Theorem YhuE(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
YbT s tx ->Ycv bs tx msg fence first s key ->
Rows s ->Yfs s bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->YnR s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & _) & _).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(YyG en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(Yx3 en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16(or_introl eq_refl))as(r & Sr & Tr & _).
assert(Ar:Yv r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(Yger s t bs tx log hp r key ret root buf
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site))H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia)
(or_introl(ex_intro _ value(conj _(conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(Yajc s bs tx msg fence first key spec hp r Created Member eq_refl Slot H(proj1 Tr)). }
destruct(Ybg s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(Ya6 s hp hp r actual(proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(Yj s tx 16=Word(Yv actual))in B;rewrite Slot in B;now injection B).
subst actual;change(Yas r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+Yas r+7<=w2n(Yv r))by lia.
exact(proj2(YaQ1 s(Yv r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.

Theorem YiuQ(start s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:
mapped start ->reached QG.entry_call start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")address ->Ya s(strlit "key")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yfs s bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->
YnR s t bs root log buf.
Proof.
intros M At Run T K(prior & (rn & N & _ & D & _) & _)Seed Base Fit Above EndBuf Floor.
destruct D as(hp & outer & registry & _ & _ & Id & (_ & _ & _ & _ & H & Lim & J & Cap & (Tr & _) & _) & _).
subst address.
exact(Yger s t bs tx log hp outer key ret root buf
(path_mapped _ _ _ _ M At)H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor
(or_intror(ex_intro _ _(ex_intro _ _(ex_intro _ rn(conj M(conj At(conj N Run)))))))).
Qed.
End Qc4X.

Module QdDj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Q3j QjB Qa06 QhC QNS Qbdx QeD QCE Q8u QNR QY QT QCT Qa9A QU Qp7 QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QHK QN Qar QG Qaz Qby QaO Qad Qeu Qng QaT QAy.
Open Scope N_scope.


Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLo Qc4X Qaxx Qad7.
Theorem Yh6G(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca root buf:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->YbS u bs tx ->YbT u tx ->
(forall spec,List.In spec tx_rows ->YfH u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Yfs u bs root ->Rows v /\Cache v /\YnR u v bs root log buf) ->
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->Ycv bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Yfs en bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YnR en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
Ycv bs tx msg fence first st ca /\Rows st /\Cache st /\YnR en st bs root log buf).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Yb2 u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuU u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu & Bu).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YhuH start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
pose proof(YhuE start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca
M Before Low After At Addr Visit Eval Ordered Read Ru(YxV _ _ _ _ _ _ Seed Bu)BsLow GapKey Above EndBuf)as Bw.
pose proof(YGc _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,Ya u(strlit "key")key ->
reached jset u(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx3 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YaDM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv(conj Cv Bv))))))).
+ destruct(Ycj1 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Yb2 u v _ _ _ _ _ _ Own Created))(conj Rv(conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval(YxV _ _ _ _ _ _ Seed Bu))as(Rv & Cv & Bw).
split;[|exact(conj Rv(conj Cv(YGc _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(Yb2 u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(YYz en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0(conj C0(fun q _=>eq_refl)))))))))as(_ & _ & _ & _ & _ & _ & _ & Result).
exact Result.
Qed.
End QdDj.

Module QcvJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qamw QjB QbDk QbDl QbzP QbjS QbDm QPb QeD Q8u Qas QY QT QP5 QaQ9 QU QbwT Qp7 QaD QQ Qa6 Qab QJ Qac Qag Qaa QN QdY QG Qaz QaZ4 Qby QaO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import QaLo QdDh Qad7 Qaxx Qc4X.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).



 
Theorem YfEi start u t ret L ws item kb root:
mapped start ->reached QG.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Yfs u bs root ->88<=w2n bs ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YnR u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra & Ca);split.
- refine(Yx7 a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(Ya2G a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yatm u t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(YdVl u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YdVj x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).

pose proof Init as(Ready & Reads & Floor & Links).
destruct(YR3 u caller YHn(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(Yeb caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YVF u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
pose proof(Yh3Z u caller bs pl rows n bo arr tx log builder msg fence first root buf
Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:YnR u z bs root log buf).
{ intros q B;rewrite(f_equal(@memory 64 _)Entry:memory z=memory caller);exact(Bc q B). }
pose proof(YiuQ start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr
M Path Eval T K Rz(YxV _ _ _ _ _ _ Seed Bz)Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import QdDj Qau2.
Theorem YeiV start u t ret ca L ws item kb root:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
Ygj bs pl bo tx log msg fence L item ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Yfs u bs root ->88<=w2n bs ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YnR u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After(RM & Index & Floor & All)Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(Yh6G start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(YcLu bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval)as(Ry & Cy).
refine(conj Ry(conj Cy _)).
exact(YfEi start x y v L ws item kb root M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End QcvJ.

Module Qc4Y.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import QjB QaTf Qavl Qay7 Qbci QhC Qbnt Qau2 QaNt Qa9L QawR QazL QPl Qf3 QeD Qa1U QaAE QAs Qb9 Qvg QaeT QbrH QNR QDP Qas QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Qaf QJ Qcn Qaa QN QdY QG Qaz Qby Qam QAy QaJe Q1m.
Import Qaht.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Import QaE Q1H Qad QY QcvJ Qbz6 QbHe QaLo QatB Qaxx Qad7 Qa1e QaR Qhk Qi7 QZ QhC QbOV.
Theorem Yhjz input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient root region:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Yb4 en bs tx msg fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,YD origin ev) ->
Yfs en bs root ->88<=w2n bs ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YZ en bs tx msg fence first(band_owns region bs buf) ->
YZ fin bs tx msg fence first(band_owns region bs buf) /\
YnR en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Good(ev & Ev)Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>YnR en x bs root log buf /\ Step x /\ R x /\ YKi en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,QjB.YbB origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qcn.Yba start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band & _ & _ & W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(Yd2B en fin P value M(conj(fun q _=>eq_refl)(conj Initial(conj Live(YuU en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Bx & Old & Tables & Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(Y5P origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(YCu en x y bs tx msg fence first Word(YuU x y bs tx msg fence first Same Domain Byte)).
- intros x(_ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My(Bx & Old & (Tables & Idx & Floor & Links) & Word)Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' & os & fs & wm & Ptr' & _ & _ & _ & TF & FM & MF & FH & _).
unfold Yo in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as <-.
destruct Seed0 as(_ & _ & Bt & Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)
Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YCu en x y bs tx msg fence first Word(conj _(Yxg x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y20 x y tx msg hp top Ptr Pt(proj1 Span)
Dom Byte(marked_links x tx Links)_).
exact(Ybjv x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Bx & Old & Tables & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/Yb4 z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\YKi z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(Ybdb input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(Yaf3 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YbEL input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ assert(Bz:YnR en z bs root log buf)by exact Bx.
pose proof(YxV _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(YGc en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:YdQ z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj RM Ix)Small)|now left]. }
destruct(YfL z bs tx key Ix Mode)as(Kp & Kb).
exact(proj2(Ya1F input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia)EndBuf)).
- destruct(YkJ z bs tx msg fence first key New Ix)as(Tx & Bl).
exact(proj2(YbjP input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia)EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(Yffd input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YCu en x y bs tx msg fence first Word
(YCu x z y bs tx msg fence first(YuU x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Bu & Old & Ready & Word)Run.
assert(Lift:forall key,YcL bs key \/Yb4 en bs tx msg fence first key ->
Yol tx key \/Yb4 u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(Yc38 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Both:YnR u last bs root log buf /\Step last).
{ pose proof(Ym2 en u move(Yh guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key /\Ycv bs tx msg fence first u key).
{ destruct(YND en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key & A & Read).
split.
{ destruct(Y5n origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & L & Placed & Gap & Rest & Prefix).
destruct(YkR origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows & Cache).
exact(YeiV bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run
(YxV _ _ _ _ _ _ Seed0 Bu)BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(YkR origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
split;[exact(YGc en u last bs root log buf Bu(proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(YCu en u last bs tx msg fence first Word Upper)).
Qed.
End Qc4Y.

Module QdDk.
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
Import QJn QjY Qa9L QazL QE0 QTC QS3 QeD Qb9 Qvg Qcji Qiw Qht QeH Qas QT Qah QU Qau Qan QaK QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qab Qai Qc8 Qaf Qao Qs2 QJ Qac Qag Qaa QN QdY Qa3 QG Qaz Qby.
Import Qaht.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Import Qc4Y QatB QaLo Qaxx Qad7 Q1H QaE.
Theorem YjJL input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->
Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,YD origin ev) ->
Yfs anchor bs tab ->88<=w2n bs ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf en ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf(Own & Bx).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(AboveKey:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(Yhjz input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0 Packet Ev(YxV _ _ _ _ _ _ Seed Bx)Low Above EndBuf Own)as(Rt & Post).
exact(conj Rt(YGc _ _ _ _ _ _ _ Bx Post)).
Qed.

Theorem Yitd input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfs anchor bs tab ->88<=w2n bs ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf x ->
band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YasQ input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(YjJL input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w anchor region tab
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Good(ex_intro _ ev(proj1(proj1(proj1(proj2(proj2 B))))))Seed Low Above EndBuf
(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End QdDk.

Module QdDl.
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
Import QjY QatB Qaht QHw QayS QaE7 QbzR QaCL Qax4 Q1H Qad7 Qaxx QaA9 QeD Qb9 Qa8w Qvg Qiw Qas QY QT Qah Qce Qan QaK QZ Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YisL input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf(R & _) (Rx & Old).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good)ev Ev)as Res.
split.
- refine(Yayg input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
- apply(YGc head x z bs tab log buf Old).
intros q W.
destruct Seed as(_ & _ & BaseTab & Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp & os & fs & wm & H & _ & Max & _ & T & F & G & Top & _).
refine(YXr input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia)_ Call).
refine(YbPI s y ev rec l q Packet Fr Slot Header _ _).
+ change(w2n hp<=scratchStart)in Max;lia.
+ intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above & _);lia.
Qed.
End QdDl.

Module QdDm.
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
Import Qa1e QatB Qay7 QaEg QbYl QHw Qad7 Qaxx Qb9 QGm QdP QcA QY QT Qa2 QBm Qce QZ Qap Qf7 QaE QBT Q8s QQ Qh3 Qab Qbq Qao QJ QeX QSr QaG QN QhU Qa3 Qaz QcZ Qhz Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Open Scope N_scope.

Import ListNotations.

Theorem YipU {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:
Yfs head bs root ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
Yb1 s x bs tx msg fence first ->
band_state head bs tx msg fence first region root log buf x ->
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres(Rx & Old)M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & Ax).
assert(Py:Yo y cursor)by exact P.
destruct(YF6(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ y t _ My(ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

pose proof Rx as(h0 & os & fs & wm & Ptr & _ & _ & Bt & Tf & Fm & Mf & Fh & _).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
assert(Frame:forall a,w2n a+8<=w2n tx \/YaOb x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(YbFv s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py _))_).
- destruct A as[L|Fz];[lia|exact(Ybfc x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec(or_introl eq_refl)data len Seg)as(O & Above).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(YaZf x bs tx msg fence first owns data _(Pres owns Rt)O Above)as(h1 & old' & fresh' & warm' & H1 & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(YZk x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(YZk x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(YZk x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(YaDG x t bs tx msg fence first cursor top _ Rx P Pt Al(conj More Cap)_ _ D Byte _).
+ exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(YGc head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QdDm.

Module QdDn.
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
Import QjY QdDm QatB QaH2 Qaht QHw QayS QaE7 Qax4 QauF Q1H Qad7 Qa8v QaA9 QaFF QeD Qb9 Qa8w Qvg Quw Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QmP QN QdY Qa3 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YisE input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yq4 msg tx s ->YfO s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Ybjh input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YipU s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf
Seed Lower EndBuf Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QdDn.

Module QcKw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qa9L Qcjc Qcjd QazL Qcje QeD Qvg Qas QT Qfq Qan QaK Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac QN Qa3 QG.
Import Qcjj Quw QauF.
Import Qaht.
Import Qcjk Q1H.
Import Qcjl.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import QaW QdDf QdDg Qc4W QdDk QdDl QdDn Qc4U QatB QbPl QaCM QHw Qad7 Qaz QlT Qcj QgW QaE QaG.
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Yits input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yq4 msg tx s ->YfO s tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->
Yfs head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(Yg7l 255(or_intror(or_introl eq_refl))main sys s t ev rec head bs tx msg fence first region tab log buf
(proj1 St)Site Fetch Ms Fr Gap(Ycz s ev rec St)Seed(proj2 Order)EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y /\C y)by exact(proj2 Done).
refine(YbdW h y ev(fun u=>Step u /\C u)r lower(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move(Old & Bx);split.
+ exact(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(YbbA head x z bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here(Old & Bx)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YdrY s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YdrO input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(YdrT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(YdrV input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrQ input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrP input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
}
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Rows & Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_ & (_ & _ & _ & _ & _ & R & _) & _) & _);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal & _).
assert(W:Ybx x msg).
{ destruct(proj1(proj2(proj2 B)))as(_ & _ & (p & A & B0 & _) & L1 & L2).
destruct(proj1(proj2(proj2 Bal)))as(_ & _ & (q & A' & B' & _) & L1' & L2').
unfold Ybx;rewrite <-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(YitS s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+ exact(Yisw input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh At Here En Call Bx).
+ exact(YisT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+ exact(Yitd input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+ exact(YisL input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Initial Bx).
+ exact(YisE input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End QcKw.

Module Qc4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QaN QcKw QatB Qad7 QbHf.
Import ListNotations.
Theorem YhGd input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->Yfs head bs tab ->88<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Seed Low High Above EndBuf Initial.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
exact(Yits s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.

Theorem YfsW input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Yq4 msg tx x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
Yek bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
88<=w2n bs ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
Yafa[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaH _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(YhGd input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After
(Y56 msg tx x en eq_refl Orders)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End Qc4Z.

Module Qbz7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaKi QXH QbnD QaeS QWp QSD QbYD QKJ QaEf Qbcd Qvg Qa4m Qas QT Qfq Qb8 Qan Qap QaE QbQ QCD QWz QaD QbK QaV Q4k Qbr Qkl QaM QQ QbZ QjR Qa6 Qab Qai QcO QoB QJ QaW Qac Qag QkZ Qaa QN QG Qaz Qj3 Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import QatB QbPl QbdB Qaxx Qad7 QPW.
Lemma Ya2f {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(YbbA head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(YdiW stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
refine(Y2K head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YkmB head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yfs head bs tab ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
(forall pre rr,evaluate(YdN(Yh f0),h)=(rr,pre) ->YaU rr ->
Live ev rec(ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(Yb7x s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Yrj pre t ev ->
W t /\Yce t).
{ intros pre((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(Ya2f head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaN _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t /\Yce t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qbz7.

Module Qc40.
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
Import QaA QcH QaNt QbnD Qf3 Qb9 Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QatB Qaxx Qad7 QZ Qaz.
Lemma YlRQ(start origin x z:S)region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall ws item,YaA x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfs origin bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state origin bs tx msg fence first region tab log buf x ->
band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (_ & _ & Bt & Tk)High EndBuf(Rx & Old).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(YXT x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc40.

Module QcvK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j Qaht QazL QK8 QaGY Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qni QiU QmP QN Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatB QbdB Qad7 Qaz.
Lemma YeD2(s u:S)head region tab op bs tx log buf msg fence first:
let Q:=band_state head bs tx msg fence first region tab log buf in
mapped s ->Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t)) ->
Q u.
Proof.
intros Q M Seed Order EndBuf K Fetch Call Step.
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
exact(band_state_frame head t(set_locals(locals s)z)bs tx msg fence first region tab log buf Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(band_state_frame head t entry bs tx msg fence first region tab log buf Fin Layout)as InBand.
destruct(YhF t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev & Cur & Empty & _).
destruct(YsT entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(band_state_frame head last u bs tx msg fence first region tab log buf End).
refine(Y2K head entry last bs tx msg fence first region tab log buf Seed Order EndBuf D B _ _ InBand).
+ intros key I;apply Keys;exact I.
+ intros q Bound;apply Words;lia.
Qed.
End QcvK.

Module QdDo.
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
Import Parameters.
Import QaG0 QaVl QauF QXH QbnD QaSC QaDT Qf3 QbpA Q5W QK8 QblF Qbgj QbKn Qckl Q4v QaIP QUK QbzH Qvg QaMZ Qckm QbGW Qas QY QT Qb8 Qan QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr QQ QaQ Qbp Qab Qkv Qai QJ QaW Qac QkZ Qaa QN QG Qaz Qad Qae.
Import Qckn.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbQ Qaw Qkl Qa6 Qap Qbz7 Qc40 QcvK QatB Qad7 Qbr Qj3.
Theorem YkmX anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Yfs anchor bs tab ->w2n buf<=w2n tx ->
let I0:=band_state anchor bs tx msg fence first region tab log buf in
(forall h pre r ev rec,reached main sys(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->YaU r ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yah bs tx ->I0 pre) ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (_ & Marks & _)
Layout SP(stop & Hstop & Al & Lim)Seed EndBuf I0 PrefixProof.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD2 s t anchor region tab op bs tx log buf msg fence first
Ms Seed(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YkmB s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))Seed EndBuf _ _).
{ intros pre rr Prefix Fl _.
exact(PrefixProof h pre rr ev rec(Yn _ _ _ _ _ _ Site Hit)Eq Prefix Fl Buf Arena Ms Fr Sep
(proj1 X) (ex_intro _ aa(ex_intro _ ak L))Order). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value & Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YaYW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YaYX s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YaYx s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data))
(Y4I s pre ev rec tail root stack Chain N Up)))). }
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ycw5 en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(YlRQ start anchor pre mid region tab top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Seed KeyGap EndBuf Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key Ikey;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key Ikey).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ycee input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End QdDo.

Module QdDp.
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
Import QaA QaV2 QaNl Qbb QON QarE Qcq QY QT QU Qqa Qoi QQ QbW Qar2 Qmy QF6 Qayq Qbf QaG QaR QN Qaq Qar Ql2 QaO Qsz Qad Qa4 Qbm QaT Qcd.
Open Scope N_scope.

Local Abbreviation setter := (Yh guestFn_htab_set).

Local Opaque evaluate Yi guestAst.

Import QaCK Qad7 QZ Qaz.
Theorem YlKi {F}(s t:state 64 F)bs tx msg fence first r hp key value ret tab(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Yfs s bs tab ->Yj t tab 56=Yj s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run(Outer & _ & Bt & Tk).
pose proof(Yc7 s hp h0 H Ptr)as E;subst h0.
destruct(Yden s msg r Slot)as(spec & Member & AtSlot).
destruct(Ybg s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya6 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(YjU s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix & tail & Pre & Last & Eold).
destruct(Ybg s bs block_rows prefix(Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & Eq0 & ((_ & Qs) & _)).
change(Yj s bs 32=Word(Yv q))in Qs.
assert(Addr:Yv q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yv r<>Yv q)by(intro Bad;exact(YadE(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
assert(Seg:YV q tab 88)by(left;auto).
destruct(Ycu s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low & Size & End).
exact(Keep tab 88(tab+n2w 56)%w Low Size End(proj1(YeZ _ _)Peer tab 88 Seg)
ltac:(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia)).
Qed.
End QdDp.

Module QcKx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QaB Qkh QlV QJf QaAU Qbrr QCE Qbge QaCK Qas QY QT QX0 Qpd QU QE7 Qfq QcK Qap QaD QQ Qgr QOR Qbq Qac QtZ QbA Q9n Qbs QxQ QaR QN Qar Ql2 QaO QcZ Qhz Qad Qcd Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.

Import ListNotations.

Import QK8 Qh5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaq QatB QaLo QdDp Qad7 Qa1e Qaxx Qaz QgA QZ.
Lemma Yjqr head region outer buf(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:
YG ev ->mapped s ->
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Ywu s(Y8(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf s ->
band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Fr M Setup RelKey Addr Run Seed Gap EndBuf(Rt & Old).
set(owns:=band_owns region bs buf)in *.
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:Yj s ev 168=Word(Yv r))by(rewrite Pa;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv r))by(rewrite Pa,A;apply Ybo).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(Yhs s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YbA3 en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men
(YgR s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)
as(Post & Keep & _).
split.
- exact(Yd4 t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YgR fin t bs tx msg fence first O Ft Post)).
- pose proof(YxV head s bs outer log buf Seed Old)as Now.
assert(Se:Yfs en bs outer)by exact Now.
pose proof(YlKi en fin bs tx msg fence first r hp addr(n2w 1)rv outer O BsR TxR MsgR Men
(YgR s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall Se)as Root.
pose proof(YaTo buf EndBuf)as Exact.
apply(YGc head s t bs outer log buf Old).
intros q A0;rewrite(f_equal memory Ft:memory t=memory fin).
destruct A0 as[Inside|[-> | -> ]].
+ apply(Keep(YE bs)(Yc5(YE bs)(YBB buf)));[left;right;auto|].
unfold YA,Yc5;lia.
+ apply(Keep bs 80 _ BsR);unfold YA;destruct Seed as(_ & _ & Bt & Tk).
rewrite Yq by(pose proof(w2n_lt log);lia);lia.
+ exact Root.
Qed.
Import QWp QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import QsK.
Import QaVr Qb4b QK8 QUK Qaw Qkl Qap QaV.
Lemma YeEw head region outer(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:
mapped x ->YG ev ->Y7 x ->Yaw x ev rec ->
Yjt x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YEg(set_locals ls(dec_clock x))ev ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf z.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body). }
pose proof(YIR bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
intros Seed Gap EndBuf Old.
exact(Yjqr head region outer buf en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body Seed Gap EndBuf(band_state_frame head x en bs tx msg fence first region outer log buf eq_refl Old)).
Qed.
End QcKx.

Module QcKy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaAU QaZ6 QUK QaJj Qvg Qom Qas QT QhS Qap QbQ Qxp QaD QaV QhE QsK Qkl QQ QjM Qao QJ QN QG Qam Qaw.
Import Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QK8 QaaU Qbo Qv3 Qaq QU Qb8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QatB Qaxx Qad7 QZ Qaz QblO.
Lemma YggA head region tab log buf(x t:S)bs tx msg fence first:
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
fresh_step x t ->band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros(_ & _ & Bt & Tk)Gap EndBuf(hp & stop & Frame & _) (Rx & Old).
split;[exact(YsX x t _ _ _ _ _ _ hp stop Rx Frame)|].
destruct Rx as(q & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yo in H,P;rewrite P in H;injection H as <-.
intros a A;rewrite Keep;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YeEc head region tab log buf(start x t:S)ev rec site args p ls rt r bs tx msg fence first:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
intros(_ & _ & Bt & Tk)Order EndBuf(Rx & Old).
split.
- exact(proj1(Ya5K(fun _ _=>False)start x t ev rec site args _ ls rt _ bs tx msg fence first Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl _ Rx)).
- destruct Rx as(hp & _ & _ & _ & H & _ & Hi & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
intros a A;rewrite Low;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcKy.

Module QdDq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcKx QcKy QatB Qbz7 Qad7 Qaz QbPl.
Import QDj QbTy QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QauI Qas QY QT Qkb QXl QGP Qb8 Qap QbV QbQ QaD QhE Qbr QpV QdN Qkl QQ QeV Qgf Qab Qao QJ Qac Qag QkZ QN QG Qy8 Qam QKi Qact Qaw Qa7.
Import QK8 QaKi QblO Qcbz QaVr.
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

Lemma YknM head region tab start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->
let Layout:=band_state head bs tx msg fence first region tab log buf in Layout s ->
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Outer BandGap B128 EndBuf Layout StartBand Lookup Seed.
assert(OrderBand:w2n(YE bs)+64<=w2n tx)by lia.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(Ya2f head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YeEc head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YbwK s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(YeEw head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(YbbA head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YggA head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QdDq.

Module QcvL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaJf QaBY QCE Qas QT QU Qa4g Qape Qan Qp7 Qaj QaD Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QjY QciB QaIq QT QU Qan Qp7 QZ QaD Qa6 QbS Qai Qcf QJ QaW QN QG Qaz Qaw Qae.

Import Qbz6 Qc4L QaLo QatB Qad7 Qaxx.
Import QNr QN1 Qaw7 QyH.
Theorem YdE5 input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(Key:YdQ en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(YJd true ex en tx target eq_refl A)(YCK ex en bs target eq_refl B)). }


destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,Yl y=Yl x ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)
by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Ya1F input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr
(proj1 Pre)(YxV head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New & Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj New(YGc head en z bs tab log buf(proj2 Pre)Frame)).
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(Yf3g en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.

Import QWp QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import QsK.
Lemma YjpF head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key Seed B1 B2 Old.
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(YdE5 input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After Seed B1 B2
(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)
RM C Idx Order Addr Mode Run).
Qed.
End QcvL.

Module Qc41.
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
Import Parameters.
Import QaG0 QaVl QauF QXH QbnD QaSC QaDT Qf3 QbpA Q5W QK8 QblF Qbgj QbKn Qckl Q4v QaIP QUK QbzH Qvg QaMZ Qckm QbGW Qas QY QT Qb8 Qan QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr QQ QaQ Qbp Qab Qkv Qai QJ QaW Qac QkZ Qaa QN QG Qaz Qad Qae.
Import Qckn.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbQ Qaw Qkl Qa6 Qap Qbz7 Qc40 QcvK QatB Qad7 Qbr Qj3.
Import QdDo QdDq QcvL Q8M QWp Qbgk QSD.
Theorem YkmA anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Yfs anchor bs tab ->w2n buf<=w2n tx ->
let I0:=band_state anchor bs tx msg fence first region tab log buf in
128<=w2n buf ->w2n log<=w2n buf ->I0 s ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP EndHeap Seed EndBuf I0 B128 LogBuf Initial.
refine(YkmX anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf _).
intros h pre result ev rec Hit Eq Run Flow Buf Arena Mx Fr Gap St Init Order.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(proj1 Joint)as Ix.
pose proof(conj Ix(conj(proj2 Orders)(proj1(proj2 Read))))as Tables.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(Yaz op)ev rec lower D Root Hit U P Time Floor Order Kind Eq Arena Fr St Init Ix)as Pricing.
refine(proj2(proj2(YknM s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab start h pre(Yaz op)result ev rec Kind(Yn _ _ _ _ _ _ Root Hit)Eq Run Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing Seed KeyGap B128 EndBuf Initial _ Tables))).
intros site args x p ls rt v z StX Handles Here AtX Enter RunX Key. split.
- exact(Yb8j input ctxt s0 k sys lower h(Yaz op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Root Hit U P Time Floor Order Gap StX Handles Here AtX Enter RunX Key).
- exact(YjpF anchor region tab buf input ctxt s0 k sys lower h(Yaz op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Root Hit U P Time Floor Order Before KeyGap After Gap StX Handles Here AtX Enter RunX Key Seed LogBuf EndBuf).
Qed.
End Qc41.

Module Qc42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QaN QcKw QatB Qad7 QbHf.
Import ListNotations.
Import QaG0 QaVl QauF QXH QbnD QaSC Qf3 QbpA Q5W QK8 QblF Qbgj QbKn Qckl Q4v QaIP QUK QbzH Qvg QaMZ Qckm QbGW Qas QY QT Qb8 Qan QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr QQ QaQ Qbp Qab Qkv Qai QJ QaW Qac QkZ Qaa QN QG Qaz Qad Qae.
Import Qckn.
Import Qc41 QaDT.
Import alignment.
Theorem YfsZ input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Yq4 msg tx x ->w2n YF<=w2n pl ->
Yut start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
Yek bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
128<=w2n buf ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
Yafa[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding(stop & H & Al & Lim)Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaH _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(YkmA head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path(Yn _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Y56 msg tx x en eq_refl Orders)
(YmY bs tx msg fence first x en Eq Read)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
SP(ex_intro _ stop(conj _(conj Al Lim)))Seed EndBuf Low ltac:(lia)Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
- change(Yo(Yl u)stop);rewrite <-End;exact H.
Qed.
End Qc42.

Module Qc43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QhC QTX Qb9 Qamx Qcjv QNR Qht QeH QY QT Qah Qau Qc5 Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qcn Qaa QN QdY QG Qaz Qby.
Import Qas Qcji QazL Qvg Qaht.
Import Qc4Y Q1H QaR Qa1e Qaxx Qad7 QcD QaLo.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Yb4 en bs tx anchor fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx anchor fence first recipient) ->
Yfj origin bs pl rows n bo arr tx log buf address anchor fence first lo ->
(exists e,YD origin e) -> Yfs en bs root ->88<=w2n bs ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YZ en bs tx anchor fence first(band_owns region bs buf) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YnR en t bs root log buf.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(Yn _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb1 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yb4 en block tx anchor fence first key ->
YcL block key \/Yb4 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yb2 en m _ _ _ _ _ _ Preserve K)]. }

assert(Mem:memory m=memory en)by exact(f_equal fst Same).
assert(Seed:Yfs m block root)by(unfold Yfs,Yd5 in *;unfold Yj in *;now rewrite Mem).
intros a InBand.
rewrite <- (f_equal(fun d=>d a)Mem : memory m a=memory en a).
refine(proj2(Yhjz input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient root region
D Sys(Yn _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Logs Act Seed BaseBS AboveBuf EndBuf(Preserve _ Rt))a InBand).
apply(Y5P origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End Qc43.

Module QdDr.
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
Import QIQ QE0 QRE QMx QR1 Qb9 Qamx Qcjw QY QT Qap QaE Qaj QaV QQ Qab Qai QdW Qao QJ Qcn Qac Qag Qov Qaa QN QdY QG Qj3.
Import QbYo Qvg Qaht Qas.
Import Q1H QaR Qa1e Qaxx Qad7 QcD QaLo Qc43 QaD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Yj3P root region sys input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybm en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YWx pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,YD origin e) -> Yfs p bs root ->88<=w2n bs ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YZ p bs tx msg fence first(band_owns region bs buf) ->
forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
YnR p t bs root log buf.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybji pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main(Yn _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YD;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
(YgF entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)Logs Act Outer BaseBS AboveBuf EndBuf Rt site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QdDr.

Module Qc44.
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
Import Qa1W QaNs Qamx.
Import QazL.



Import Qj8.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Import Qa08 QQN QhN QcA Qcu Qau QfE Qc8 Qth Qae.
Import QacN QyV QaPh QbpI Qaht Qvg QcH Qf3 QaD QNd Qan.
Import QaYU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.

Context(a:word 64).
Hypothesis Range:w2n bs<=w2n a /\ w2n a+8<=w2n tx.
Local Abbreviation Step:=(fun x:S=>memory x a=memory pre a).
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma YgzC(Low:sourceBase<=w2n bs)input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p(fun u=>Ready u /\Step u)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr site args Here x b ls rt r y At(Init & Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split.
- exact(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x YgL ls rt r y At Init Enter Run Flow).
- transitivity(memory x a);[|exact Old].
exact(YcuV input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim(proj1 Range)ltac:(lia)Run Flow).
Qed.
Lemma Yj24 input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
transitivity(memory x a);[|exact Old].
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(LogSpan:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma Yj4c(x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init & Old);split.
- exact(YaPV pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- now rewrite(f_equal fst E:memory y=memory x).
Qed.

Lemma YgAr input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t) ->
(forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YbMx as Check.
refine(YtX prologue p Both Yj4c YFt _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y1u f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u args0 bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u args0 bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcG x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
split.
+ exact(YcuW pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+ exact(Yj24 input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M
(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX(proj2 Prev)Body).
Qed.
End Prologue.
End Qc44.

Module QdDs.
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
Import Qig QcH QIQ Qf3 Qb3J Qb3K QMx Qb3L QbKo Qa62 QR1 Qax5 Qca1 QakG Qamx QaIu QY QT Qah Qj7 Qan QZ Qbg QaE Qaj QbK QQ Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qj3.
Import QST QbO0 QbO1 Qcjx QbO2 QbpI Qvg Qaht QazL Qas QaD Qad Qae.
Import QdDr Qc44 Qa5M QK8 QatB QmS Qel Qap Q1H Qa1e Qaxx Qad7 QaLo Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Yj2L head region tab sys input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->YaI7 en t rec ->
memaddrs t=memaddrs en ->be t=be en ->
Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,YD origin e) -> Yfs head bs tab ->88<=w2n bs ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows Opened Dt Bt Logs Act Outer BaseBS AboveBuf EndBuf KeyGap(Rt & Old).
split.
{ exact(proj1(YggK pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>False)input ctxt s0 k lower en t rec
D U P(Yn _ _ _ _ _ _ Sys Main)Data Dom Byte Time Low T J Rows Opened Dt Bt _ Rt)). }
destruct Opened as(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals).
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

pose proof(YxV _ _ _ _ _ _ Outer Old)as SeedPre.
pose proof SeedPre as(_ & _ & Bt0 & Tk).
pose proof(proj1 T)as(h0 & _ & _ & _ & _ & _ & Lim0 & _ & TF & FM & Top & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0 /\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:Yen child cr a0).
{ pose proof(proj2 Fr)as(Roof & _).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(f_equal fst End:memory t=memory final).
transitivity(memory entry a0).
2:{ rewrite Older by lia;rewrite(f_equal fst Data:memory en=memory pre);exact(Old a0 Inside). }
refine(proj2(YYN entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(YaYJ pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(Ya1y origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(PriorMem:forall a,Yb7d bs tab log buf a ->memory p a=memory pre a).
{ intros a I;rewrite(f_equal memory E:memory p=memory entry),Older,(f_equal fst Data:memory en=memory pre);[reflexivity|].
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(Yj3P pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first tab region sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Logs Act(YxV _ _ _ _ _ _ SeedPre PriorMem)
BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt))as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
transitivity(memory pre a0);[|symmetry;exact(PriorMem a0 Inside)].
refine(proj2(YgAr pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed(PriorMem a0 Inside))Body Flow TimeP _
(YgzC pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit A Fr))).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a0 Inside);exact(PriorMem a0 Inside).
Qed.
End Prologue.
End QdDs.

Module QdDt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Q7M Qbz6 Qc4W QaLo QbHe QatB QDj QhC Qad7 QJ3 QWp QarQ QSD Qaxx Qaw8 QblJ QeD QR9 QUK Qvg QDP Qas Qxq QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj QaD Qhk QhE Qkl QQ Qa6 QOR Qab Qai Qao QJ QaW Qac Qaa QN QG Qaz Qam Qaw Qae.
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

Theorem Yj16 head region tab input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR s ws bs item(proj1 Cx)Placed)as(Low & End).
intros Seed KeyGap LogBuf EndBuf Old.
destruct(band_state_frame head x(set_locals ls(dec_clock x))bs tx msg fence first region tab log buf eq_refl Old)as(Own0 & Pre).
pose proof(YxV _ _ _ _ _ _ Seed Pre)as Sy.
destruct Names as[->| ->].
- destruct(YbwX bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.

pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
destruct(Ya1F input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz & Post).
exact(conj Rz(YGc head en z bs tab log buf Pre Post)).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(YbjP input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz & Post).
exact(conj Rz(YGc head en z bs tab log buf Pre Post)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yfpc input ctxt s0 k sys en z val lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab
D Sys Path U P Time Floor Before After Seed KeyGap LogBuf EndBuf(proj1(proj1 Ix)) (proj1 Ix)Addr KeyArg(conj Own0 Pre)Run).
Qed.
End Loss.
End QdDt.

Module QdDu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbPl QcKy QcKx QcvL QdDt Qbz7 QatB QDj QyJ QaeS Qad7 Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QbOP QeD QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD QhE Qbr QpV QdN Qkl QyH QQ Qa6 QeV Qgf Qab Qai Qao QJ QaW Qac Qag Qaa QN QG Qaz Qy8 Qam Qact Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YiUf head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->
Yfs head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intros Outer LogBuf EndBuf Old.
exact(YdE5 input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After Outer LogBuf EndBuf
(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)
RM C Idx Order Addr Mode Run).
Qed.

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

Lemma Yj35 head region tab input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Yfs head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand.
pose proof(proj2 Order)as OrderBand.
pose proof KeyGap as BandGap.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.

set(LayoutAt:=band_state head bs tx msg fence first region tab log buf).
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(Ya2f head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ya68 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YeEc head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
split.
+ exact(proj1(YcnP input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+ intros Ry;exact(YiUf head region tab buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key Outer LogBuf EndBuf Ry). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
exact(Yj16 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Outer KeyGap LogBuf EndBuf Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(YeEw head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(YbbA head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YggA head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QdDu.

Module QdDv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdDu Qbz7 QatB QDj QbpD QbwN QXH QaeS Qad7 Q8v QWp Qcbw QSD QeD QKJ QaEf Qvg Qa4m Qas Qxq QT Qfq Qb8 Qan Qap Qbu QaE Qgx QbQ QWz QaD QaV Qbr Qkl QaM QQ Qa6 Qai QcO QJ QaW Qac Qag Qaa QN QG Qaz Qj3 Qaw Qa7.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj2o head region tab input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yfs head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
let W:=band_state head bs tx msg fence first region tab log buf in
W s ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Outer B128 LogBuf EndBuf W StartBand Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(YdKY s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->W pre).
{ intros pre result Run Fl.
exact(proj2(proj2(Yj35 s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand))). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Yrj pre t ev ->
W t /\Yce t).
{ intros pre((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(Ya2f head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(YWC t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(Yrj pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaN _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(band_state_frame head mid t bs tx msg fence first region tab log buf Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End QdDv.

Module QdDw.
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
Import QjB QaG0 Qqx Qbxb Q8L Qh0 QauF QXH Qbxc Q5W QiF QbwM QvN Qbrz QWp QarQ Qcvi QSD QbpC Qaw8 QayA Q4v QbTm QblJ QaIP Q8u QaMZ Quw QDP Qb8 Qp7 QaK Qcc Qgx QuH Qpb Qbr Qkl QaQ Qbp Qaz Qaw.
Import Q1H.
Import Qcjy.
Import QaDT QaSC.
Import Qig QcH QIQ Qf3 Qb3J Qb3K QMx Qb3L QbKo Qa62 QR1 Qax5 Qca1 QakG Qamx QaIu QY QT Qah Qj7 Qan QZ Qbg QaE Qaj QbK QQ Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qj3.
Import QST QbO0 QbO1 Qcjx QbO2 QbpI Qvg Qaht QazL Qas QaD Qad Qae.
Import Qc3r QbnD QK8.
Import Qa5M.
Import QdDs QdDv QatB Qad7 QcvK Qc3q.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
Yfs anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf s ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (Target0 & Marks & _)
Layout Good SP Outer BaseBS B128 AboveBuf EndBuf StartBand.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD2 s t anchor region tab op bs tx log buf msg fence first
Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yj2o s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target Outer B128 ltac:(lia)EndBuf StartBand _).
intros pre u en mid value Exec(target & PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact E).
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaQK s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YaJX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaI4 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YaJY s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(YvP input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables & Journal).
pose proof(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ybw2 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYh h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(Ybh7 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(YkR pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(Yqb pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
refine(Yj2L pre bs pl rows n bo arr tx log s buf address lo kb msg fence first anchor region tab sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout _ Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt Good(ex_intro _ ev E)Outer BaseBS AboveBuf EndBuf KeyGap Held).
destruct(YgAf s bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ _=>False)input ctxt s0 k sys lower h pre op None ev rec kb D Root Hit U P Time Floor Order KeyGap Op H Exec Flow Before After Buf Arena Fr Sep(proj1 X)Layout Init Safe Seed Target)
as(((_ & ((Data1 & _) & _)) & _) & _ & _).
intros ws0 item0 L0 _ _ Rows0 Cache;exact(conj(proj1 Data1 L0 Rows0)(proj2 Data1 ws0 item0 kb Cache)).
Qed.
End QdDw.

Module Qc45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Import QaN QcKw QatB Qad7 QbHf.
Import ListNotations.
Import QaG0 QaVl QauF QXH QbnD QaSC Qf3 QbpA Q5W QK8 QblF Qbgj QbKn Qckl Q4v QaIP QUK QbzH Qvg QaMZ Qckm QbGW Qas QY QT Qb8 Qan QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr QQ QaQ Qbp Qab Qkv Qai QJ QaW Qac QkZ Qaa QN QG Qaz Qad Qae.
Import Qckn.
Import Qc41 QaDT.
Import alignment.
Import QdDw QaIM Q1H.
Theorem YfsY input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Yq4 msg tx x ->w2n YF<=w2n pl ->
Yut start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->
Yek bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
128<=w2n buf ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
Yafa[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaH _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(paid_dispatch_band head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path(Yn _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Y56 msg tx x en eq_refl Orders)
(YmY bs tx msg fence first x en Eq Read)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End Qc45.

Module QdDx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QLy QhC QJ3 QWp QarQ QSD Qbgm Qaw8 QeD Qa5C Qamx QaAU QUK Qvg Qas QY QT QU Qkb Qan Qap Qaj QaD Qhk QUu QQ Qa6 QOR Qab Qai Qao QJ QaW Qcn Qac Qaa QN QG Qam.
Import QbeR QbTG QK8.
Import QatB Qad7 Qbz7 Qaz.
Import QbHe Qbz6 QaLo Qaxx.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem create_account_band head region tab ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work Outer KeyGap LogBuf EndBuf Prior.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YaQI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YiY _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Prior)as(Rg & Old).
pose proof(YxV _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state en bs tx msg fence first region tab log buf z)
by exact(conj(proj1 Held)(YGc _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(Ya1F input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YbjP input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QdDx.

Module QdDy.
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
Import QDj QaNt Qbru QPl QvN Qaf6 QWp QSD Qbdw Qaxv QKJ QUK Qvg Qas Qqa Qan Qap QbQ QaD QQ QN Qaw Qae.
Import QbJ7 QK8 Qaq Qad.
Import QatB Qad7 Qbz7 Qaz.
Import Qaxx QZ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Local Abbreviation Has:=(fun x=>band_state head bs tx msg fence first region tab log buf x).

Theorem YifN h early second:
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->
mapped h ->YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
Y1H(creation_cut early second)h(fun x=>
((Ykc s x bs tx msg fence first ev rec watch /\
Has x /\Yux s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
YjB bs pl rows n bo arr tx log buf msg fence first x /\Yk1 s x ev msg) /\
Yab x ev /\Y7 x) /\record_words s x rec).
Proof.
intros Seed KeyGap EndBuf M Steps;apply(Yasn _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W & Lx & Rest) & Bg) & Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yaa hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YaNn early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(Yc7 x hp q H Q)as ->;exact Bound. }
destruct(YbZw s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
pose proof(proj1(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out(proj1 I)))as Res.
destruct Lx as(R & Old);split;[exact(Res _ R)|].
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(Yc7 x hp hp0 H Ptr)as Eq;subst hp0.
pose proof Seed as(_ & _ & G1 & G2).
intros q Iq.
assert(Range:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(lia)ltac:(lia));exact(Old q Iq).
Qed.
End Prefix.
End QdDy.

Module QdDz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qca2 Qbrv QLy Qcbo QbKc Qbru Qf3 QvN Qaf6 QWp QSD Qaxv Qbgm QeD QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QDP Qas QY QT Qah Qkb Qau Qel Qb8 Qan QaK Qap QbQ Qaj QaD QhE QawO QbY QUu Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa Qjr QN QG Qaw.
Import Qc3s Qc3t QaKi QblO QK8.
Import QatB Qad7 Qbz7 Qaz.
Import QdDx QdDy QcKy.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YifF head region tab input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
Live ev rec watch pre /\record_words s pre rec /\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Outer KeyGap LogBuf EndBuf Prior.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Out:YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
}
pose proof(YifN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head region tab h early second Outer KeyGap EndBuf Mh Out)as Pair.
set(LayoutAt:=fun x=>band_state head bs tx msg fence first region tab log buf x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(Ya2f head x z bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YaTR s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H Prior)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\YJ q f args).
{ destruct early;[exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YbNc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
pose proof Layout as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(YkR s ws bs item(proj1 Cx)Placed)as(Low & End).
exact(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work Outer KeyGap LogBuf EndBuf Lx0). }
subst f.
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YeEc head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer(proj2 Order)EndBuf Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End QdDz.

Module QdDA.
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
Import QIQ QhC QS8 Qaht QazL QE0 QbO2 QbO1 QMx QbO0 QeD Qb9 Qvg QbYo Qas QY QT Qdd Qcr Qc5 Qj7 Qan QZ QaE Qaj QaD QbK QQ QbZ Qab Qai QC6 Qaf QJ Qac Qaa QN QdY QG.
Import Qc43 Qc44 Q1H Qad7 Qa1e QaR QaLo Qaxx QmS Qel Qap Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_band region tab sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first recipient ->
Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,YD origin e) -> Yfs pre bs tab ->88<=w2n bs ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->
YZ pre bs tx msg fence first(band_owns region bs buf) ->
YnR pre entry bs tab log buf -> YnR pre final bs tab log buf.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Logs Current SeedPre BaseBS AboveBuf EndBuf KeyGap Rt0 OpenKeep.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
pose proof SeedPre as(_ & _ & Bt0 & Tk).
pose proof(proj1(proj1 Init))as(h0 & _ & _ & _ & _ & _ & Lim0 & _ & TF & FM & Top & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0 /\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:Yen child cr a0).
{ pose proof(proj2 Fr)as(Roof & _).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
transitivity(memory entry a0).
2:exact(OpenKeep a0 Inside).
refine(proj2(YYN entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YD p child)by(change(YD(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yb2 entry p _ _ _ _ _ _(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yajf input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
assert(Old:YnR pre p bs tab log buf).
{ intros q I;rewrite(f_equal memory E:memory p=memory entry);exact(OpenKeep q I). }
pose proof(transfer_switch_band tab region origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key)Logs Current
(YxV _ _ _ _ _ _ SeedPre Old)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt0))as KeepLayout.
transitivity(memory pre a0);[|symmetry;exact(Old a0 Inside)].
refine(proj2(YgAr pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed(Old a0 Inside))Body Flow Cut _
(YgzC pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit Act Fr))).
- change(YgE(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yahv input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ rewrite(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good a0 Inside);exact(Old a0 Inside). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End QdDA.

Module Qc46.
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
Import QIQ QbTo Qb3M QSu QbYF QaDC QSv Qa09 QazL Qf3 Q1H QvN QyV QaRb Qb9 Qamx QbpI QDP Qah QiP QcO Qac Qad Qaw.
Import QhC QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW Qaht QE0 Q5W QeD Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg Qcc QFC QaD QQ Qa6 QbS Qab Qai QBe QJ QaW Qag Qaa QmP QN QkW QdY QG Qaz Qbl.
Import Qc3v QAs Qaq.
Import QV3.
Import QdDA QatB QaLo Qad7 Qaxx Qcvk.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yele(head:S) (region:word 64->N->Prop) (tab:word 64) (start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached Yz s YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\Yaw a ev rec /\Yaw z ev rec /\
Yn5 a ev rec /\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf z ->
band_state head bs tx msg fence first region tab log buf last.

Theorem YigR head region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n YF<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yce s ->
Yfs head bs tab ->88<=w2n bs ->
w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yele head region tab boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good Placed Outer BaseBS AboveBuf EndBuf KeyGap.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
unfold Yele.
pose proof(YfJ6 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Dispatch Clock Floor Front Before After Layout Good Placed)as Rel.
intros a z last ev rec ca sender sp m v Data(X & Old).
split;[exact(proj1(proj2(Rel a z last ev rec ca sender sp m v Data)_ X))|].
destruct Placed as(parent & pr & _ & _ & _ & E0 & _).
destruct Data as(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqZ ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & BT0x & TF0 & FM0 & Top0 & FH0 & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YmK s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ya1y s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
assert(Mem:YnR z entry bs tab log buf).
{ pose proof Outer as(_ & _ & BT0 & TK).
intros q I;apply Lower.
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log s buf address lo kb msg fence first region tab sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke Good(ex_intro _ parent E0)
(YxV _ _ _ _ _ _ Outer Old)BaseBS AboveBuf EndBuf KeyGap X Mem)as Final.
intros q I;rewrite(f_equal fst End:memory last=memory final), (Final q I);exact(Old q I).
Qed.
End Qc46.

Module QdDB.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QdV QaB QhC Qb9 Qbuc QY QT QU QQ Qac Qag Qaq QdY Qar QaO Qad Qbm QaT Qcd Qav.
Import QckF Qbgi Qeu.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem Yid3 {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Yb4 s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:Yv stored=Yv row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yv stored))in Stored;
change(Yj s tx 56=Word(Yv row))in Cell;congruence).
rewrite Val in Slot.
destruct(YkP s mid 56 "addr" tx(Yv row)addr(proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
intros Base.
pose proof(proj1(proj2(proj2 Ready))created_row _ Member Cell)as Bound.
refine(Yd4z s mid hp row addr bs tx Map Ptr Hi Live Base ltac:(lia)ltac:(lia)ltac:(lia)_).
right;exists en,fin,value;exact(conj Entry(conj Exit(conj T(conj K(conj V Body))))).
Qed.
End QdDB.

Module QdDC.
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
Import QJf QjB QhC Q2R Qcuw QaNt QPl QazK QAs Qb9 Qa5C Qamx QCE Q8u QYe Qas QT QU Qan Qp7 QaK Qaj Qvz QGB QaD QQ QbZ Qa6 Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qaz Qad.
Import QbHe QcvJ QaLo Qa1e QaR Qaxx Qad7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).

Theorem Yid6 tab region input ctxt initial k sys d(s t:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->Yba boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygj bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
Yfs s bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YZ s bs tx msg fence first(band_owns region bs buf) ->
YnR s t bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaN _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Yb1 s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb2 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ydpo input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K
(YcK s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(YcD s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb1 s u bs tx msg fence first)by
(intros X H;exact(proj1(Yxg z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru & Cu).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Ylm input ctxt initial k d _ u D Sd(Yn _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof Ru as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof New as(R & Index & Ord1 & All).
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Yb2 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Key)as Kg.
destruct(YkJ g bs tx msg fence first ca Kg(proj1(proj2 Tg)))as(Tk & Bk).
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
assert(Mem:memory g=memory s)by exact(f_equal memory E).
destruct(YbjP input ctxt initial k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Visit)U P Get ltac:(lia) (proj1 Tg)Floor ca Tk Bk Arg
(Ya1 s g _ _ _ _ _ E _ Rt)
(YxV s g bs tab log buf Outer ltac:(intros q Iq;now rewrite Mem))High ltac:(lia)EndBuf)as(_ & Band).
destruct Live as(p & _ & _ & _ & Hp & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold Yo in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
assert(Init:YnR s u bs tab log buf).
{ intros a InBand.
pose proof Outer as(_ & _ & G1 & G2).
assert(Bounds:w2n bs<=w2n a /\w2n a+8<=w2n tx).
{ destruct InBand as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia)ltac:(lia)),(Band a InBand),Mem;reflexivity. }
pose proof(YeiV bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb tab
M0(Yn _ _ _ _ _ _ Site At)Base Span Gap Order High After New K Ru Cu A
(or_intror(Yb2 s u _ _ _ _ _ _ Pass Key))Body(YxV _ _ _ _ _ _ Outer Init)
ltac:(lia)AboveBuf EndBuf)as Last.
intros q Iq;rewrite(f_equal memory End:memory t=memory last),(Last q Iq);exact(Init q Iq).
Qed.
End QdDC.

Module QdDD.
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
Import QJf QjB Qc1q QhC Qau2 QbYm QzY QcuA QcaV Qa8s QaRb QaJT Qamx QCE Q8u Qvg Qaa4 Qas QT Qan Qp7 QaK Qaj QGB QaD QQ Qa6 Qab Qai QJ Qcn Qac Qaa QN QdY QG Qaz.
Import Qb9 QdDB QdDC QcvJ QaLo Qa1e QaR Qaxx Qad7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlzX tab region input ctxt initial k sys d(s z:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->Yba boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygj bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
Yfs s bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YZ s bs tx msg fence first(band_owns region bs buf) ->
YnR s z bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F)Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(Yn _ _ _ _ _ _ Path Del)as Da.
pose proof(Yn _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(YcK x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(YcD x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(Ylm input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(YcLu bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(YbpY input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & Transfer & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd(Yn _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ycsf c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(Yb2 c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(Yn _ _ _ _ _ _ Path Inc)as De.
pose proof(YfEi bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb tab
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done
(YxV s a bs tab log buf Outer ltac:(intros q I;now rewrite(f_equal memory A:memory a=memory s)))ltac:(lia)AboveBuf EndBuf)as Clear.
pose proof(Yid3 c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk ltac:(lia))as Marked.
assert(Init:YnR s e bs tab log buf).
{ intros q I.
pose proof Outer as(_ & _ & G1 & G2).
assert(Bounds:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(f_equal memory E:memory e=memory v),(Marked q(proj1 Bounds)(proj2 Bounds)),
(f_equal memory B:memory c=memory b),(Clear q I),(f_equal memory A:memory a=memory s);reflexivity. }
pose proof(Yid6 tab region input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
(YxV _ _ _ _ _ _ Outer Init)AboveBuf EndBuf
(Ya1 v e _ _ _ _ _ E _(Pass _(Ya1 b c _ _ _ _ _ B _
(proj1(proj2 Transfer _(Ya1 s a _ _ _ _ _ A _ Rt)))))))as Nonce.
intros q I;rewrite(f_equal memory F:memory z=memory f),(Nonce q I);exact(Init q I).
Qed.
End QdDD.

Module QdDE.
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
Import QJf Q3j QjB QhC Qa8s QcuB Qaht Qh0 Qf3 QvN QCE Q8u Qvg Q8y QDP Qas QT Qan Qp7 QaK Qbg QaD Qa6 Qai QJ Qac QN QdY QG Qaz Qad Qbl.
Import QdDD QaLo Qa1e QaR Qaxx Qad7 QZ QmP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYy tab region input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)en ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->Yl t=Yl z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
Yfs a bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YZ a bs tx msg fence first(band_owns region bs buf) ->
YnR a t bs tab log buf.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
pose proof Rows as Ra;pose proof C as Ca.
destruct(YkR a ws bs item(proj1 Ca)Placed)as(Base & Span).
assert(Initial:YnR a en bs tab log buf).
{ pose proof Outer as(_ & _ & G1 & G2).
pose proof Rt as(h0 & _ & _ & _ & _ & _ & Lim0 & BT & TF & FM & MF & FH & _).
change(w2n h0<=scratchStart)in Lim0.
intros q I;apply Outside.
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YbN _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(YlzX tab region input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace(YxV _ _ _ _ _ _ Outer Initial)AboveBuf EndBuf
(Yiz a en _ _ _ _ _ _ Rt Dom Byte _ _))as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;lia.
- intros q I;rewrite(f_equal memory End:memory t=memory z),(Result q I);exact(Initial q I).
Qed.
End QdDE.

Module Qc47.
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
Import QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW QE0 Q8y Qgg Qbg QFC QBe QaW Qag QmP QkW Qbl.
Import Qc3u Qcvk QAs QazL Qaq.
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Import Qc46 QdDE QatB QaLo Qaxx Qad7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yell(head:S) (region:word 64->N->Prop) (tab:word 64) (start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YaqG y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Yb4 after bs tx msg fence first ca ->
Yn5 after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
Q after ->YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf after ->
band_state head bs tx msg fence first region tab log buf y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YjpP head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yfs head bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
Yele head region tab start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yell head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Next. unfold Yell.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step(Rt & Old).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(YbW6 a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(YafB a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YaNj en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(Ycog input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz & Dz).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:Yrk a z bs tx msg fence first).
{ refine(Ypv a en z _ _ _ _ _ _
(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(Yiz a en bs tx msg fence first X R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr0 len I)as(_ & _ & Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YA in C0;lia. }
pose proof(YiYy tab region input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step
(YxV _ _ _ _ _ _ Outer Old)AboveBuf EndBuf Rt)as TraceBand.
assert(AtZ:band_state head bs tx msg fence first region tab log buf z)
by exact(conj(proj1(Rel _ Rt))(YGc _ _ _ _ _ _ _ Old TraceBand)).
destruct(YaAu en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(band_state_frame head z y bs tx msg fence first region tab log buf E AtZ)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yei z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(band_state_frame head last y bs tx msg fence first region tab log buf(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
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
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc47.

Module QdDF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QDj QhC QE0 QPl QbJ7 Qf3 QaeS QazK QvN QJ3 QWp QarQ QeD Qb9 Qa9H Qa5C QbrB Qamx Qvg QDP Qas QT QU Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QOR Qai QJ QaW Qac Qag Qaa QaR QN QkW QG Qad Qa7.
Import QbeR QbTG QK8 Qaq.
Import QbHe Qbz6 QatB QaLo Qaxx Qad7 Qaz QZ.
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

Theorem Yk6W head region tab input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf x ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Ycv bs tx msg fence first u addr /\Live ev rec a u /\band_state head bs tx msg fence first region tab log buf u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns & R & Own)Run Outer KeyGap LogBuf EndBuf Prior.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\YeG g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Key.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(YkJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(YaDJ input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(YfL g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yb4t x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(YgR x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgF z u _ _ _ _ _ addr Keep).
apply(Yk7 bs tx msg fence first g z addr Preserve).
exact(YgF x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode). }
assert(HeldU:band_state head bs tx msg fence first region tab log buf u).
{ destruct(band_state_frame head x g bs tx msg fence first region tab log buf E Prior)as(Rg & Old).
pose proof(YxV _ _ _ _ _ _ Outer Old)as Seed.
enough(Ok:band_state g bs tx msg fence first region tab log buf z).
{ destruct Ok as(Rz0 & Band);split;[exact(Keep _ Rz0)|].
destruct Rz0 as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
pose proof Outer as(_ & _ & G1 & G2).
intros q Iq.
assert(Range:w2n bs<=w2n q /\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(pose proof(proj1 Order);lia)ltac:(lia)),(Band q Iq);exact(Old q Iq). }
pose proof Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(Ya1F input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(YkJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YbjP input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yqz g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaVI input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+ pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(YkJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(Yak1 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QdDF.

Module QdDG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjB QhC Qau2 Qaht Qh0 Qf3 QvN QWp QeD Q8u Qvg QYe Quw QDP Qas QT QBZ QU Qp7 QaK Qap QGB QaD QQ Qa6 QJ Qaa QN QG Qaz.
Import Qbif Qbnt QAs.
Import Qckp QcvJ QatB QaLo Qaxx Qad7.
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

Theorem Yk6V head region tab input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)u ->
mapped start ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
Yfs head bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf u ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run Outer AboveBuf EndBuf(Rt & Old).
split.
{ exact(proj1(Qckp.YggJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run _ Rt)). }
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
destruct(YkR s ws bs item(proj1 Cx)Placed)as(Base & Span).
refine(YGc _ _ _ _ _ _ _ Old _).
exact(YeiV bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr L ws item kb tab
M0(Yn _ _ _ _ _ _ Site Path)Base Span Sep Order High After(conj RM(conj Index(conj Floor All)))
K At(Cache ws item kb Cx)Arg Key Run(YxV _ _ _ _ _ _ Outer Old)ltac:(lia)AboveBuf EndBuf).
Qed.
End Loss.
End QdDG.

Module Qc48.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrA Qbun Qa5x QPY QbeP QaEJ.
Import QGw QIQ QZi QbrM Qaht QazL QE0 QFO Qcbq Qcbr QPb QWp QbKf QeD Qb9 Qvg Q8y Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG Qaz.
Import Qcko QK8 QaKi QaVr QcJN Qckp.
Import QdDF QdDG QatB Qad7.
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

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YfsJ(start:S)kb(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\Ycv bs tx msg fence first en addr /\
Live ev rec(ev+n2w 112)%w en /\band_state head bs tx msg fence first region tab log buf en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Definition YhGn(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\band_state head bs tx msg fence first region tab log buf after /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykq4 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yfs head bs tab ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YfsJ start kb post last ev rec ca o ->
exists hit,YhGn start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack Outer AboveBuf EndBuf
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Res & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(Yk6W s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run Outer KeyGap ltac:(lia)EndBuf Res)
as(u & t & v & At & A & KeyU & Lu & Ry & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
pose proof(Yk6V s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit Outer AboveBuf EndBuf Ry)as Rel.
destruct(Ydbd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT & Step).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split.
{ exact(band_state_frame head t after bs tx msg fence first region tab log buf E Rel). }
split;[exact(YiR start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPb.Yk5(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qc48.

Module QdDH.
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


Import Qi7 QdV QaA QaB Qa1e Qad7 Qaxx QfR Qcp Qas QY QT QX0 QU QcD Qan QZ Qaj QRr Qg6 QMX QQ QbZ Q8H Qsk Qn5 QKg Qv3 Q0P QOR QTy Qab Qai Qip QJ QfY Qac QgA Qaa Qbf QaG QaR QKO QN Qaq QG Qaz Qad Qbo Qvr.

Import Qbz6 QcKr Qnu.
Import QbHe QatB QaLo.
Theorem Yiqs {F}(x y:state 64 F)addr val bs pl rows n bo arr tx log builder msg fence first head region outer buf:
mapped x ->Yak x bs pl rows n bo arr tx log builder msg fence first ->
YeR x bs 72 20 addr ->Ya x(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region outer log buf x ->
band_state head bs tx msg fence first region outer log buf y.
Proof.
intros M RM Q A Mark Initial Gap L(Rt & Old).
pose proof(YxV _ _ _ _ _ _ Initial Old)as Seed.
set(owns:=band_owns region bs buf)in *.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ x bs tx msg fence first O)by exact(Yp6 x bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
assert(Post:YZ y bs tx msg fence first O /\Yfs y bs outer /\frozen O bs x y).
{
pose proof Q as(hp & row & H & Slot & _).
destruct(Yoj x y bs(Yv row)val(proj1 M)Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as <-.
refine(YeOw outer bs tx msg fence first O BsR TxR MsgR x x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body(conj RO(conj Seed(fun _ _=>eq_refl)))).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yv row));rewrite Entry;exact(proj2 Slot).
}
destruct Post as(ROz & (_ & Final & _) & Fz).
split;[exact(Yd8 y bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
refine(YGc _ _ _ _ _ _ _ Old _).
pose proof Seed as(Name & Root & Bt & Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc5(YE bs)(YBB buf)).
split;[left;right;auto|unfold YA,Yc5;rewrite YaTo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QdDH.

Module Qc49.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaVk QZi QUL QaeS QWp QarQ QKJ QbpS Qvg Q8y Qas QT QU Qke Qb8 Qap QaD Qa0 QQ Qab QJ Qac Qag QbA Q9n QaR QN Qa7.
Import Qcbz QK8 QaVr QbpT.
Import QcKx QatB Qad7 Qaz.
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

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem YijI(start x t:S)ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya x(strlit "contract_address")ca ->
Ywu x(Y8(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(Ys4,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->
band_state head bs tx msg fence first region tab log buf x ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga)Write Layout Outer KeyGap B128 Held.
destruct(YjR x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_ & _ & _ & _ & Cell).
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
exact(band_state_frame head z(set_locals(locals x)z)bs tx msg fence first region tab log buf eq_refl
(YeEw head region tab x z ev rec Ynr p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe))Outer KeyGap B128 Held)).
Qed.
Definition YfsR(start:S)kb(post last:S)ev rec ca o:Prop:=
exists u w final,
reached after_sender post Ygs u /\Yl u=Yl post /\
evaluate(Ys4,u)=(None,w) /\reached after_sender post Y9J w /\
Ya w(strlit "contract_address")ca /\Live ev rec(ev+n2w 112)%w w /\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf w) /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,YZ w bs tx msg fence first owns /\owns ca 24) /\
evaluate(Y9J,w)=(o,final) /\Yl last=Yl final.

Theorem Ykrw(start:S)kb(post last:S)ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya post(strlit "contract_address")ca ->Ywu post(Y8(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,YZ post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
band_state head bs tx msg fence first region tab log buf post ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->
YaqI post last o ->YfsR start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Outer KeyGap B128 Warm.
destruct(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yhv _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Ywu u(Y8(memory u)ev 168)ca).
{ change(Ywu(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
pose proof(YiR start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(Ydp2 s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(YijI start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Outer KeyGap B128
(band_state_frame head post u bs tx msg fence first region tab log buf Eq Held)).
Qed.
End Loss.
End Qc49.

Module Qc5a.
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
Import Qbe QaV9 Qa5C Qaj QaW Qcn Qag QmP.
Import QDj QaKI QZi QbpT Qf3 QaeS QvN QWp QarQ Qcav Qcjz Qamx Qvg QDP Qas QT QU Qfq Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
Import QbYG Qcvl QaVr QK8 QaKi QaEJ QPW.
Import Qc49 QcKv QatB Qad7 QbPl Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Theorem YidD head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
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
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Held en ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns & R & Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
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
pose proof(YaN _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)Outer KeyGap LogBuf EndBuf
(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(YbbA head y _ bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yfsu(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YRv v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YRv,v)=(o,final) /\Yl last=Yl final.

Theorem Ykq1 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
YfsR s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
Yfsu start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf
(u & w & fin & _ & _ & _ & At & Key & L & (LayoutX & Res) & _ & High & (owns & R & Own) & Run & Exit).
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
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR w ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yqz en z ws bs).
{ exact(Yc5V ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(YidD head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(Ycz s ev rec St)Q))).
- exists more;exact(conj(YgR z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qc5a.

Module Qc5b.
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
Import Qa5x QPY QZi Qbum QRK QaXW QWp QaEJ QPW Qvg Qas QY QU Qap QWz QaD QQ QgR Qab QJ Qac Qaa QaR QN.
Import Qcvm QbeP QaKi QK8.
Import QatB Qad7 Qbz7 Qaz.
Import Qc5a.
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

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YfsA(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFg v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YFg,v)=(o,final) /\Yl last=Yl final.

Theorem Ykrd start kb post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->

Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
Yfsu s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yvh ev rec v last /\refund_path v last) \/
YfsA start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf(v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yvh ev rec v final).
{ refine(YaQW ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto. }
split;[|exact(refund_trans v final last(Yaf0 v final ev Fr(conj G(conj D(conj B W))))(YAR final last Exit))].
exact(YvY ev rec v final last Back(YIL ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YPc post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(YWA start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(Ya2f head v u bs tx msg fence first region tab log buf Outer Order EndBuf(Yaf0 v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc5b.

Module QbPm.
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
Import QaV9 Qf3 QvN Qa9H Qa5C QDP Qaj QaW Qag Qe4.
Import QDj Qa5x QPY QZi QbeP QbG8 QbX2 QaeS QWp QarQ Qvg Q8y Qas QY QT QU Qke Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
Import Qcvn QbTG QaVr QK8.
Import QatB Qad7 Qbz7 Qaz.
Import Qc5b QbHe QaLo Qaxx.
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

Theorem Yiqe head region tab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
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
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x /\Ya x(strlit "addr")target /\
Held x /\C x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf x) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns & R & Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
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
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YgR mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR en ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST e bs tx msg fence first target
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk & Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaN _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ destruct(band_state_frame head en e bs tx msg fence first region tab log buf eq_refl Prior)as(Re & Old).
destruct(YbjP input ctxt s0 k e mid value lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P Get(N.le_trans _ _ _ Time T) (proj1 Ix)Sponge target Tk Bk eq_refl Re
(YxV _ _ _ _ _ _ Outer Old)KeyGap LogBuf EndBuf)as(Rmid & Band).
exact(band_state_frame head mid x bs tx msg fence first region tab log buf eq_refl
(conj Rmid(YGc _ _ _ _ _ _ _ Old Band))). }
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(Yak1 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yfsw(start:S)kb(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\Ya x(strlit "addr")ca /\
Live ev rec(ev+n2w 112)%w x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf x) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit /\reached after_sender post gc_t2 z /\
Ya z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem Ykq7 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
YfsA s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
Yfsw start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf
(w & fin & At & Key & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Yiqe head region tab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Q8y.YiR start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res))
as(x & exit & SiteX & KeyX & Held & Lx & (Sx & Rx0) & Keep & Rest & Done).
pose proof(conj Sx Rx0)as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YPc w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QbPm.

Module Qc5c.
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
Import QaA QjB QbjM QbjN Qbdu Qlj QaW Qnu QaG QkW.
Import QDj Qa5x QPY QZi QaV9 Qbxa QbX3 Qf3 QaeS QvN QWp QarQ QbX4 Qamx Qvg Qbdv QDP Qas QY QT QU Qke Qb8 Qan Qap QaD QQ QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qa7.
Import Qh5 QbG9 QK8 QaVr Qb9 QbYp Qaq Qad.
Import QatB Qad7 Qbz7 Qaz.
Import QdDH QbPm Qaxx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Theorem YkUE head region tab ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YbB o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
Yb1 en z bs tx msg fence first ->Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf en ->
band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga)Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(YkR o ws bs item(proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(YjS input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(Ya8T input ctxt s0 k en z lower ws hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)
U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop & Out).
intros Pass Seed KeyGap EndBuf(Rx & Old);split;[exact(Pass _ Rx)|].
intros q I;rewrite <- (Old q I).
apply(window_low _ _ _ _ _ _ Out);pose proof Seed as(_ & _ & Bt0 & Tk);
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yfsy(start:S)kb(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\Ya z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec(ev+n2w 112)%w z /\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\band_state head bs tx msg fence first region tab log buf z) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,YZ z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem Ykra input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->
Yfsw s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
Yfsy start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al Seed KeyGap B128 EndBuf
(x & exit & z & v & final & At & Key & L & (Stored & Res0) & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\band_state head bs tx msg fence first region tab log buf u /\Yqz x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I & H & Px & Band & Keep).
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)(conj(band_state_frame head a b bs tx msg fence first region tab log buf E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Pm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(Yck0 ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(Yiqs m y ca r bs pl rows n bo arr tx log builder msg fence first head region tab buf
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Seed KeyGap B128 Pm)as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La & Ra & Pa & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(Yc65 ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YkUE head region tab ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held Seed KeyGap EndBuf Pa)as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Pz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YPc x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qc5c.

Module QdDI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrA Qbun Qa5x QPY QbeP QaEJ.
Import QGw QIQ QZi QbrM Qaht QazL QE0 QFO Qcbq Qcbr QPb QWp QbKf QeD Qb9 Qvg Q8y Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG.
Import Qcko QK8 QaKi QaVr QcJN Qckp.
Import QatB Qad7 Qbz7 Qaz.
Import Qc48 Qc5c.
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

Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem Ykrl start kb(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
Yfsy s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
YfsJ s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F Outer KeyGap EndBuf
(p & v & final & At & CA & Val & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YawX u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(YPc p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re & Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YWA start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 p en ev Fr G)Stored)as Storage.
pose proof(Ya2f head p en bs tx msg fence first region tab log buf Outer KeyGap EndBuf(Yaf0 p en ev Fr G)Res)as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Yk7 bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QdDI.

Module QdDJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QbJ9 QaPZ QhC Qf3 QaeS QvN QJ3 QWp QarQ QbjQ QeD Qa5C Qamx Qvg QDP Qas QT QU Qke Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QgR Qai QJ QaW Qac Qaa QmP QN QG Qa7.
Import QbeR QbTG QaVr QK8 QaKi QPW.
Import QbHe Qbz6 Qbz7 QatB QaLo Qaxx Qad7 Qaz.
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

Theorem YiiL head region tab input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post Outer KeyGap LogBuf EndBuf Prior.
pose proof(proj1(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR pre ws bs item(proj1 Cx)Placed)as(Low & End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(band_state_frame head z post bs tx msg fence first region tab log buf eq_refl _).
assert(Initial:band_state head bs tx msg fence first region tab log buf g).
{ refine(Ya2f head pre g bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory pre g _)Prior).
destruct Frame as(Gl & Dom & Byte & Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct Initial as(Rg & Old).
pose proof(YxV _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state g bs tx msg fence first region tab log buf z)
by exact(conj(proj1 Held)(YGc _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(Ya1F input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+ assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct(YkJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YbjP input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QdDJ.

Module QdDK.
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
Import QaUD QbGX Qbun Qa5y Qbrw QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht QFO QbKw QbjQ QaEJ QY QU Qau Qia Qqa QZ QawO QbY Qa6 QdY Qjp.
Import QcJM QcJL Qc3w Qc3x Qcvl Qcvm Qcvn QbG9 Qcko QaKi.
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import QaDT QaSC.
Import Qcvj QbnD QK8 Qaxv Qbr.
Import QatB Qbz7 Qad7 Qc47 QdDI Qc48 QdDJ Qc49 Qc5a Qc5b QbPm Qc5c.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfJw head region tab(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Ycx bs tx msg fence first s ev ->
Yn5 s ev rec ->
(exists tail root stack,YaK s ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid y r ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YzL s pre ev rec ->Yek bs tx msg fence first pre ->Q pre ->
evaluate(Yby,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybjj en mid ev bs tx msg fence first o ->
band_state head bs tx msg fence first region tab log buf pre ->
band_state head bs tx msg fence first region tab log buf y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YifH head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yfs head bs tab ->128<=w2n buf ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
Yell head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YfJw head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Next. unfold YfJw.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail & root & stack & Chain & Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit)Initial.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YiiL s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP Outer KeyGap ltac:(lia)EndBuf Initial)as Wpost.
pose proof(Ycj9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(YcUI _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(Ya2f head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wpost)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YaT9 h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
pose proof(Ykq1 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf
(Ykrw s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Outer KeyGap B128 Warm))as Alive.
destruct(Ykrd s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(Ya2f head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back(proj2 Sv))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(Ykq7 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf Deploy)as Checks.
pose proof(Ykra s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Outer KeyGap B128 EndBuf Checks)as Collision.
pose proof(Ykrl s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Collision)as Nonce.
destruct(Ykq4 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Outer AboveBuf EndBuf Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Wafter & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ya24 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YcLK after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy & Back).
split;[exact(Ya2f head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wafter)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ya3p _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Wafter).
+ intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YQE _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(YaUv _ _ _(proj1 Me)_ _ Caller).
* unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 s after ev rec _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))_).
intros q0([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End QdDK.

Module QdDL.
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
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import QaDT QaSC.
Import Qcvj QbnD QK8 Qaxv Qbr.
Import QatB QdDz QdDK Qc47 Qc46 QcvK Qad7.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yidb anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
Yfs anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
band_state anchor bs tx msg fence first region tab log buf s ->
band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields)Old
Layout Good SP Outer BaseBS B128 AboveBuf EndBuf Prior.
pose proof Old as(Target0 & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
pose proof(YigR anchor region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Root Site Time Floor SP Before After Layout Good ltac:(exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1(proj1 X))))))
Outer BaseBS AboveBuf EndBuf KeyGap)as Launch.
pose proof(YjpP anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Root Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Launch)as Opened.
pose proof(YifH anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Root Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Opened)as Next.
refine(YeD2 s t anchor region tab op bs tx log buf msg fence first
Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Yckb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaU rr ->
band_state anchor bs tx msg fence first region tab log buf pre).
{ intros pre rr Prefix Fl0.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(YifF s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)Outer KeyGap ltac:(lia)EndBuf Prior)as(_ & _ & Held);exact Held. }
destruct(YO0 h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(band_state_frame anchor pre y bs tx msg fence first region tab log buf Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YhF pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YM9 _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QdDL.

Module QckG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdDL QatB QbHf QauF QaDT QaIM Q1H Qad7 Qpx Qho Q4v Qvg Q8y QdA Qas QT QU Qan Qa1 QaN QaD Qpb QQ QaQ Qbp Qai QJ Qac Qaa QN QG Qaz.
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
Definition YebR {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf :=
let I:=band_state head bs tx msg fence first owns tab log buf in
(forall mid fin,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
Yl y=Yl fin ->I mid ->I fin).
Lemma YhGJ n:List.In n Yfi ->
n=240 \/n=245 \/List.In n[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164].
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)[240;245;241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164])Yfi=true)
by(vm_compute;reflexivity).
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v & In & Eq);apply N.eqb_eq in Eq;subst v.
destruct In as[<-|[<-|In]];auto.
Qed.
Theorem YfsV input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
Yq4 msg tx x ->w2n YF<=w2n pl ->
Yut start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->
Yek bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
128<=w2n buf ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YH+24<=w2n buf ->w2n buf<=w2n tx ->
YebR head x t bs tx msg fence first region tab log buf ->
Yafa[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf Fin.
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
assert(Kind:w2n op=240 \/w2n op=245).
{ destruct(YhGJ _ Writers)as[H|[H|H]];[auto|auto|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaH _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(Yidb head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path(Yn _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Y56 msg tx x en eq_refl Orders)
(YmY bs tx msg fence first x en Eq Read)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut & pre & A & B & C & L & E & Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QckG.

Module QckH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QalQ QasL Qad7 Qaxx QaNl QY QT QNj QuV QZ QaD QrK QaR Qaq Qar Qaz Qad Qeu Qbm.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
 
Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo:
YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YbT x tx ->w2n tx<=lo ->w2n bs<=w2n tx ->
Ybtq x log bs(w2n tx-w2n bs).
Proof.
intros(prior & State & Floor)Fields End Low.
destruct State as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>exists i,w2n i<w2n count /\Yj x(YgA log i)0=Word tab).
destruct(Yc8y P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & Q).
destruct(proj1 Group r J)as(R & Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
* destruct Q as(i & Lt & T).
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Bound:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word(Yv r) ->
w2n tx<=w2n(Yv r)).
{ intros off Io S;destruct(YUJ off Io)as(spec & Tin & _ & Eq);subst off.
pose proof(Fields spec _ Tin S);lia. }
pose proof(Ytj x hp r c k R Seg).
assert(A:w2n tx<=w2n(Yv r)).
{ destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Bound off);[cbn in Io|-*;tauto|exact S].
- apply(Bound 32);[cbn;auto|congruence].
- pose proof(Floor _ Reg);lia. }
unfold YS;lia.
* apply(Apart log YH c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;contradiction. }
intros i tab Lt T;apply Cover;[exists i;auto|].
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->
exists r,Yv r=tab /\List.In r allrows).
{ intros off Io S;destruct(YUJ off Io)as(spec & Tin & _ & Eq);subst off.
destruct(Ybg x tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sq) & _)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+ apply(SlotMember 32);[cbn;auto|congruence].
+ destruct(Cv tab Reg)as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.

Lemma YeCG {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns tab buf:
YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YbT x tx ->w2n tx<=lo ->88<=w2n bs ->
w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yfs x bs tab ->YZ x bs tx msg fence first owns ->
YHF x y log ->YnR x y bs tab log buf.
Proof.
intros Live Fields End Low Key LogHi Hi Seed Rt Pass.
destruct Rt as(h & os & fs & ws & Hp & _ & _ & Bt & Tx & Fm & M & H & _).
assert(Fit:forall u,Yo x u ->w2n bs+(w2n tx-w2n bs)<=w2n u).
{ intros u Hu;unfold Yo in Hp,Hu;rewrite Hu in Hp;injection Hp as <-;lia. }
destruct(Pass bs(w2n tx-w2n bs) (fun _=>False)Low ltac:(lia)Fit
(journal_before_transaction x bs pl rows n bo arr tx log address builder msg fence first lo Live Fields End ltac:(lia)))as(_ & Words).
destruct Seed as(_ & _ & L & R).
intros a P;apply Words;unfold YA.
destruct P as[A|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt log);lia);lia.
Qed.
End QckH.

Module Qc5d.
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
Import QaA QaLo QckH Qa1e QcH Qr2 Qad7 Qtj Qaxx Qb9 Qpa QaRe Qas QY QbC Qa1 Qbj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qac QbW QcP QqQ QaR QN Qar Qaz QqW QaBk Qcb.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaR QaXU QdA QY Qpa Qr2 QaD Qb3n Qac QJ QLE Qc5 Qh8 Qa1 Qep QyC QqQ Qah QcO QU QiR Qoc.
Import QckG QatB QmP.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X /\YnR head x bs tab log buf).


Definition YhF8(x y:state 64 F):Prop:=
forall mid ep fin,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->evaluate(YfB,ep)=(None,fin) ->
Yl y=Yl fin ->G ep ->I ep ->I fin.

Theorem YhF9 x y:
mapped x ->G x ->L x ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Yfs head bs tab ->YhF8 x y ->
YebR head x y bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Seed Child mid fin Site Frame Done Run End(Rm & Km).
destruct(YafT mid fin Done Run)as(ep & _ & Epi & Branch).
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply Yxi;[exact Frame|exact Live]).
pose proof(YxV _ _ _ _ _ _ Seed Km)as Em.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After ltac:(lia)Addr Epi)as((Ge & Pres) & _ & _ & _ & Pass).
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(YeCG mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf
Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
pose proof(conj(Pres X Rm)(YGc _ _ _ _ _ _ _ Km K):I ep)as Ie.
destruct Branch as[(Stop & Root)|(Test & At & Arm)].
- destruct(evaluate_invariants _ _ _ _ Root)as(D & _ & B & _).
pose proof(YP _ _ _ _ Epi M)as Me.
split.
+ refine(Yiz ep fin _ _ _ _ _ X(proj1 Ie)D B _ _).
* intros k InK;refine(Yao k(fun _=>false)_(YoH,ep)(proj1 Me)_ _ _ Root).
-- apply forallb_forall;intros item _;reflexivity.
-- destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
* intros;now rewrite(YMG _ _ Root).
+ intros q InQ;rewrite(YMG _ _ Root);exact(proj2 Ie q InQ).
- exact(Child mid ep fin Site Frame Epi Test At Arm End Ge Ie).
Qed.
End Driver.
End Qc5d.

Module Qc5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qh8 Qav QeO QfF QbF QcO QN QQ Qni Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qtj QbM QaE.
Import QaKA QuV Qr2 Qas QaD.
 
Import QbdB QatB Qad7 Qaz.
Theorem YhF7 {F}(head s t:state 64 F)bs tx log buf msg fence first region tab:
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
mapped s ->band_state head bs tx msg fence first region tab log buf s ->
Yce t ->evaluate(Ywz,s)=(None,t) ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Seed KeyGap EndBuf Ms Old Stack Run.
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
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Y2K head s _ bs tx msg fence first region tab log buf Seed KeyGap EndBuf D B Keys _ Old).
intros q Q;apply Words;lia.
Qed.
End Qc5e.

Module QcKz.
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
Import QaA QaLo QckH Qa1e QcH Qr2 Qad7 Qtj Qaxx Qb9 Qpa QaRe Qas QY QbC Qa1 Qbj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qac QbW QcP QqQ QaR QN Qar Qaz QqW QaBk Qcb.
Import Qc5d Qc5e QbGC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaR QaXU QdA QY Qpa Qr2 QaD Qb3n Qac QJ QLE Qc5 Qh8 Qa1 Qep QyC QqQ Qah QcO QU QiR Qoc.
Import QckG QatB QmP.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X /\YnR head x bs tab log buf).


Definition YfsE(x y:state 64 F):Prop:=
forall mid ep fin en z result,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->evaluate(YfB,ep)=(None,fin) ->
Yl y=Yl fin ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
G en ->I en ->I z.

Theorem Yfsx x y:
mapped x ->G x ->L x ->Yce y ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Yfs head bs tab ->YfsE x y ->
YebR head x y bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Stack Fit Low Before Key Hi Bt After Addr Seed Child.
refine(YhF9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y
Mx Gx Live Fit Low Before ltac:(lia)Hi Bt After Addr Seed _).
intros mid ep fin Site Frame Epi Test At Arm End Ge Ie.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(YP _ _ _ _ Epi M)as Me.
destruct(YcIo ep fin Me Arm)as(en & z & Same & Visit & Exit).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Pass:forall a b,Yl b=Yl a ->I a ->I b).
{ intros a b E;exact(band_state_frame head a b _ _ _ _ _ _ _ _ _ E). }
specialize(Child mid ep fin en z).
destruct Exit as[(rv & Return & FrameZ)|(exn & Throw & h & u & H & Catch & U)].
- exact(Pass z fin FrameZ(Child _ Site Frame Epi Test At Arm End Same Visit(or_introl(ex_intro _ rv eq_refl))Return Gen(Pass ep en Same Ie))).
- pose proof(Child _ Site Frame Epi Test At Arm End Same Visit(or_intror(ex_intro _ exn eq_refl))Throw Gen(Pass ep en Same Ie))as Iz.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact Me).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YP _ _ _ _ Throw Men)).
apply(Pass u fin U).
refine(YhF7 head h u bs tx log buf msg fence first _ tab Seed ltac:(lia)Bt Mh(Pass z h H Iz)_ Catch).
change(Yce(Yl y))in Stack;rewrite End,U in Stack;exact Stack.
Qed.
End Driver.
End QcKz.

Module QckI.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.

Import QR5 QbNw Q6d QcJ.
Import Qmj QbSg QbW3 QJ QaC Qdr QT7.
Import QRe Qet QbQ QUq QahF QbSf Q7k.
Import QQd QdL Qee QaL Qar QgR.
Import Qb9L.
Import Qamb Qbt0 QaJM QbM Q9R Qtj Qas QbC QlT QfG Qeu QtA.
Import Qb3i QbdB QatB Qad7 Qaz Qb9 QaA Qaq.
Theorem YkMP {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yn7,s)=(None,t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YaMp s ev fence ->G s ->Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv & (Warm & Fields) & Old) (_ & _ & Bt & Tk)High EndBuf(R0 & Old0).
destruct(Yfuc s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)
as(Early & Accounts & Names & FT).
destruct(YgVl s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(_ & (hp & old & fresh & warm & Lay & LK)).
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(hs & top & Hs & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1 Lay)as(H & _ & _ & _ & Tx & _ & MF & _).
assert(hs=hp)by(unfold Yo in H,Hs;rewrite H in Hs;now injection Hs);subst hs.

split.
- exact(YXT s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 Lay)Hst Al Span BG TG D B LK _ R0).
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import QBl Qqk QwA Qbr QBk QuS Qni.
Theorem Ygpc {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YaMp s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow Seed High EndBuf B0.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
destruct(Yfub head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU & _).
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

refine(Y2K head u t bs tx msg fence first region tab log buf Seed High EndBuf D B _ Low _).
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YkMP head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab M Fr Ix Valid SetData Pl Bo Floor Inv Seed High EndBuf B0).
Qed.
End QckI.

Module QckJ.
Import Qbb7 QaMV Qa5r Qan.
Import QcK Qcj.
Import Qcb.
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

Import QaJM QcFu Q9R QauF QA6 QcK QmD Qaf Qac QbA.

Import Qcd.
Import Qb2V QatB Qa1e Qad7 Qb9 Qaz QaLo.
Import QaA Qam0 Qcbp Q8i QadU Qas QgW Qcj QFK QY QT Qyl QX0 QU QsA Q6d QBk QuS QZ Qap QaE Qm4 Qbr QQ QwA Qqk Qbf9 QaH Qcf QaG QmP QaR QN Qaq Qay QBl Qai0 Qad QRe Qae.
Theorem YhIo {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage tab region:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->YeH s bound child account storage ->
Ybf s child msg ->YG child ->
evaluate(Yht,s)=(None,t) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->region b len) ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call(_ & _ & Bt & Tk)High EndBuf IncludeR(Rt & Old).
pose proof(proj1 Inv)as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Gr & _).
destruct(YSu s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_ & A & K).
pose proof Access as(AT & KT & _);pose proof Links as(LA & LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:Yjr s msg 152).
{ intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-.
exists account;split;[rewrite AT,LA;apply Ybo|exact A]. }
assert(AK:Yjr s msg 160).
{ intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-.
exists storage;split;[rewrite KT,LK;apply Ybo|exact K]. }
destruct(YftA en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(YaFA s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(proj1(proj1 Orders))
(YbnR s en msg 152 eq_refl AA)(YbnR s en msg 160 eq_refl AK)Links Fr Body)as(_ & _ & _ & _ & Early & _).
destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Debit).
split.
- destruct(YagV en last bs tx msg fence first(band_owns region bs buf)child bound account storage ret k M Name Fr
(Yh5 s en bound child account storage eq_refl Access)Links
(Ya1 s en _ _ _ _ _ eq_refl _ Rt)
ltac:(left;apply IncludeR;left;left;left;split;reflexivity)
ltac:(left;apply IncludeR;left;right;split;reflexivity)
ltac:(left;apply IncludeR;right;split;reflexivity)Body Debit)as(_ & Post & _).
exact(Ya1 last(set_locals(locals s)last)_ _ _ _ _ eq_refl _ Post).
- pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
intros q Iq;change(memory last q=memory head q);rewrite Early;[exact(Old q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QckJ.

Module Qc5f.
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
Import QN QT QQ QaO QU QZ QY Qm4 QaE QdL QaL Qap QQd Qbev QaxV QKb Qm5 Q8r QbaU Q9B QxN QP2 Qa2 Qbt0 QbM Qtj Qas QlT Qeu QtA QwM.
Open Scope N_scope.
Local Opaque Yi evaluate.
 
Import QabO QatB Qad7 Qb9 Qaz.
Theorem Yfuo {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YaiM bs tx msg((old++fresh)++warm)parent fence in
Yiy s parent P /\Yuh s P) ->
evaluate(Yc0,s)=(None,t) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Gap Ch(Stack & Handles)Pl Bo(Inv & (Warm & Fields0) & Old)Sites E(_ & _ & Bt & Tk)High EndBuf(R0 & Old0).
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
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,YdbM bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i Yzi ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>YbRb s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).

assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
split.
- refine(YXT s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layout P A Span _ _ Dom Byte LK _ R0);apply Keys;cbn;auto.
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qc5f.

Module Qc5g.
Import QaA.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.

Import QR5 QbNw Q6d QcJ.
Import Qmj QbSg QbW3 QJ QaC Qdr QT7.
Import QRe Qet QbQ QUq QahF QbSf Q7k.
Import QQd QdL Qee QaL Qar QgR.
Import Qb9L.
Import Qamb Qbt0 QaJM QbM Q9R Qtj Qas QbC QlT QfG Qeu QtA.

Import Qpb QV2 Qb3i Qb2V Qqk QwA Qbr QgW Qcj QWy QBk QuS Qcd.
Import QbdB QatB Qad7 Qaz QckI QckJ QaA Qaq.
Theorem YfW5 {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
YxA u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YaMp u parent fence ->G u ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv & Ord)Run Flow Seed KeyEnd EndBuf B0.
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

assert(FC:YaMp c parent fence).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold YaMp;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yfue head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)bound x y
M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Ym7 s u child msg Mem Links)Fc Roll)
as(Ta & Oa & _).
pose proof(YftL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
pose proof(YhIo head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)bound x y tab _
M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Ym7 s u child msg Mem Links)Fc Roll
Seed KeyEnd EndBuf(fun _ _ W=>or_introl W)B0)as Ba.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(Ygpc head c t Yy8 parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow Seed KeyEnd EndBuf _).
refine(Y2K head a c _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf D B(fun k _=>Y5v a c None k(proj1 Ma)Account)_ Ba).
destruct Fr as(Pf & Roof & _).
intros z Bound;apply(YKC a c parent None(proj1 Ma)Act Account z).
intros i I E;subst z;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616 in *.
rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.

Qed.
End Qc5g.

Module Qc5h.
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
Import QN QU Qap QQ QJ QZ QaE QaL QbU Qqk Qcj Qpb Qm4 QbQ Qa2 QuS QQ9 QbV Qbw Qb3j Qtj Qvk Qni QbM Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbdB QatB Qad7 Qaz QckI QckJ QaA Qaq.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs tx msg fence first tab log buf:word 64)(region:word 64 -> N -> Prop).
Context(Seed:Yfs head bs tab)(High:w2n(YE bs)+64<=w2n tx)(EndBuf:w2n buf<=w2n tx).
Let Good:=band_state head bs tx msg fence first region tab log buf.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)(Yae true::Yie)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)(Yae true::Yie)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykjd(s t:state 64 F)hi:
mapped s ->hi+32<dimword 64 ->Ywl s scratchStart hi ->
evaluate(YrJ,s)=(None,t) ->Good s ->Good t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(Yao7 s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yae true::Yie) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Y2K head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply K;now left].
Qed.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgHB(s t:state 64 F) (ev:word 64)r:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(YiF,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yae true::Yie) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

refine(Y2K head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply HK;lia].
Qed.


Import Qow QJ8 Qm5 QcE Qyl QwA QyE Qbr Qah Qce Qoj QaE.
Import Qb3i QBk QwM Q8r QY.

Lemma Yki7 root(start s t:state 64 F)kind r hi:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
hi+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart hi)) ->
evaluate(YiG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->Ywl u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yji u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YkE u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(Ykjd u t hi
(YP _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.


Theorem Ykjk root(start s t:state 64 F)kind ev r hi:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG ev ->YD s ev ->hi+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yki7 root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u ev).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgHB u t ev _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.




End Suffix.
End Qc5h.

Module QdDM.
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
Import QN QT QQ QaO QU QZ QY Qm4 QaE QdL QaL Qap QQd Qbev QaxV QKb Qm5 Q8r QbaU Q9B QxN QP2 Qa2 Qbt0 QbM Qtj Qas QlT Qeu QtA QwM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbdB QatB Qad7 Qaz QckI QckJ QaA Qaq.
Import QuS Qc5f QabO Qc5g Qc5h QbC Qb3i QBk Qyl.
Import QcsX Qqk QJ Qpb Qcj QbQ Qvk QaL Qow QQ9 QwA Qbr.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem YjZm root(start s u t:state 64 F)kind child parent previous rec r hi tab:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->YD u parent ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO u ->
hi+32<dimword 64 ->
(forall p v,(p=Yji \/p=YkE) ->reached root start p u ->
evaluate(p,u)=(None,v) ->Ywl v scratchStart hi) ->

w2n child+280<=w2n parent ->
(forall hp old fresh warm,YUE u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YaiM bs tx msg((old++fresh)++warm)parent fence in
Yiy u parent P /\Yuh u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,u)=(Some r,t) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run Seed KeyEnd EndBuf B0.
apply(Ykjk head bs tx msg fence first tab log buf _ Seed KeyEnd EndBuf root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(YfW5 head s u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Joint Ch Fr Low Gap Parent M Name Active Buf(YheC u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)
View Pl Bo(or_introl(proj1 Su))Gu Arm OK Seed KeyEnd EndBuf B0).
- unfold YkE in Arm,Site.
destruct(YoZ Yc0 YtA _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Arm OK)as(c & Succ & End).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
injection View as Mem Dom Be.
assert(Zero:Yj c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold Yzi;cbn;tauto).
unfold Yj;rewrite Mem;exact(proj1 SO). }
refine(Ygpc head c v YtA parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(or_intror eq_refl) (YP _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK Seed KeyEnd EndBuf _).
exact(Yfuo head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
M Fr Above Name Active Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Dispatch.
End QdDM.

Module QdDN.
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
Import QbdB QatB Qad7 Qaz QckI QckJ QaA Qaq.
Import QdDM QbC.
Theorem YjGz {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:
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
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf s ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run Seed KeyEnd EndBuf B0.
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
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(I:=band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf).
assert(Iu0:I u).
{ refine(Y2K head s u _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Keys;now right.
- intros;now rewrite Mem. }
assert(Gl:I last).
{ refine(YjZm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
finish_body s s u last kind child parent previous rec result(w2n parent)tab Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View
Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch Seed KeyEnd EndBuf Iu0).
intros p v Which _ Arm.
exact(Ydje head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }

exact(band_state_frame head last t _ _ _ _ _ _ _ _ _(eq_sym End)Gl).
Qed.
End QdDN.

Module QcKA.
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
Import QaA QaLo QckH Qa1e QcH Qr2 Qad7 Qtj Qaxx Qb9 Qpa QaRe Qas QY QbC Qa1 Qbj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qac QbW QcP QqQ QaR QN Qar Qaz QqW QaBk Qcb.
Import Qc5d Qc5e QbGC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qb3n QJ QLE Qc5 Qh8 Qa1 Qep QyC QqQ Qah QcO QU.
Import QckG QatB QmP.
Import QalQ QasL Qr2 Qazo Qpx Qtj QaXU Q4v Qb9 Qpa Qbwn QdA QY QiR Qoc QaD Qpb QQ Qac QaR QN.
Import QcaW Qbro QatP QaA Qas.
Import QcKz Qcjq QdDN Q7G.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X /\YnR head x bs tab log buf).


Definition Yfsz(x y:state 64 F):Prop:=
forall mid ep fin en z result,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->evaluate(YfB,ep)=(None,fin) ->
Yl y=Yl fin ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
G en ->I en ->(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2)) ->I z.


Theorem YfsF start x y:
mapped x ->G x ->L x ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfs head bs tab ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
Yek bs tx msg fence first x ->
Yfsz x y ->
YfsE head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Pl Bo Seed Sep Bank Joint Read Create
mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply Yxi;[exact Frame|exact Live]).
assert(Cut:clock mid<=clock x)by(pose proof(Y4b _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
destruct(Ydng start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en M Gm Gen Lm Fit Before After ltac:(lia)Addr Frame Cut Sep Bank Joint Read Epi Test Same)
as[(Entry & _)|Tag].
- assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi M)).
destruct Entry as(J & child & rec & parent & prev & kind & message & St & Link & Kind & Above & Saved & Fr & Lo & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & Rlog).
exact(YjGz head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Men Gen J St Link Kind Above Saved Fr Lo Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval Seed ltac:(lia)Bt Ien).
- exact(Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien Tag).
Qed.
End Driver.
End QcKA.

Module QdDO.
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
Import QcH QaKh QbOT QbPe Q2r Qf3 Q1H Qtj Qada Qafz Q45 Q6g Qpa QcuW Qbnx QcuX QbTB Qa4s Qcvy QabQ Q8i QadU QTz Qvg Qa5v QaRc Qb3y QbM Qas QY QU QatP QZ QaE QbQ Qm4 QaD Qpb QQ QKc QOg Qqk Qcf Qac QaS Qni QaR QN QdO Qet.
Import QctM.
Import Qb3j.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdB QatB Qad7 Qaz QckI QckJ QaA Qaq.
Import Qc5g QbC.
Lemma YheV(head mid x:S)bs tx msg fence first tab log buf region parent prev:
Yl x=Yl(Ye2 mid parent prev) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf mid ->
band_state head bs tx msg fence first region tab log buf x.
Proof.
intros X Seed KeyEnd EndBuf B0.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yae true::Yie) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
refine(Y2K head mid x _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Names;now right.
- intros;now rewrite MemX.
Qed.

Lemma YiIE(before s mid x v:S)o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
mapped s ->mapped mid ->G mid ->Yqj s mid bs tx msg ->YaDA s mid child ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) ->
Yl x=Yl(Ye2 mid parent prev) ->
mapped x ->Ya x(strlit "child")child ->
evaluate(Yji,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf mid ->
band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf v.
Proof.
intros G builder M Mid Gm Replay Safe Parked Return High X Mx Name Arm Flow PlF BoF Seed KeyEnd EndBuf B0.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YJ6 child a Fc(or_intror L)))).

pose proof Safe as(Keep & Keys).
assert(St:Ya0 mid child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YaJW s mid child child Safe Fc(or_introl eq_refl)Pl). }

destruct(Replay
(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:Yez bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-.
exact(Y6o s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y6o s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yae true::Yie) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(BufferX:Yab x parent).
{ apply(Yio mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Ye2 mid parent prev));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(Gx:G x).
{ eapply YuC;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
refine(YfW5 head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow Seed KeyEnd EndBuf _).

exact(YheV head mid x _ _ _ _ _ _ _ _ _ parent prev X Seed KeyEnd EndBuf B0).
Qed.
End QdDO.

Module QdDP.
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
Import Qam0 QbPe QblD Q1H QbTB Q8i QadU Qvg Qa5v QabO Q9E Qb3y Qas QY Qyl Qa2 QU QBk QTm Qm5 QatP QZ Qap QaE Qm4 QaD Qbr QQ QOg Qcf Qac QN QBl Q8r Qai0.
Import Qtj Qni QbM.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yae true::Yie)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbdB QatB Qc5f Qaz Qad7.
Theorem Yiij(head s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first region tab:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow Seed KeyEnd EndBuf B0.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
refine(Y2K head s t _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Be _ _ B0).
- intros k InK;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
apply Keys;apply in_or_app;now right.
- intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption.
Qed.

Theorem Yijh(head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yckc head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf u ->
band_state head bs tx msg fence first region tab log buf v.
Proof.
intros builder Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity)Arm Ok Seed KeyEnd EndBuf B0.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(YP _ _ _ _ Succ Mu)as Mc.
refine(Yiij head c v parent previous o bs pl rows n bo arr tx log buf msg fence first region tab
Mc Fr Low Gap Bc Ic Tail Ok Seed KeyEnd EndBuf _).
exact(Yfuo head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End QdDP.

Module Qc5i.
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
Import QcH QjB QcKe QaKh QbYB Qb4g Qc4g QbPe Qae7 Qckj QcKf Qh0 Qr2 Qada Q6g QcKd QabQ QTz Q8L Qvg Q8y Qa5v QaRc Qas QY Qah Qjq Qce Qcz QuS Qp7 QatP QaE QaD QbK QJ8 QQ Qab QJ Qac QaS Qaa QN QG QcE.
Import QcsX Qpa Qtj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QU Qc5h QatB QdDO QdDP Qad7 Qaz QaA QbC.
Lemma Yk40 input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab:
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
YjD before en ->Yw0 before msg ->
(exists ws item,YaA before ws item /\YaA en ws item) ->
YBl bs pl rows n bo arr tx log buf msg fence first en ->
Yq9 before en child rec parent prev(n2w 2)message rest ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->
mapped en ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Qcz.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
(forall sn mid,Yl sn=Yl en ->evaluate(Yco,sn)=(None,mid) ->
returned_deposit en sn mid child message ->Yj mid child 160=panSem.Word(n2w 0) /\
(forall low,YaG low(globals en) ->YaG low(globals mid)) /\
((exists L,Ybs en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L /\
~Ybs mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->
False) /\
(exists ws item,YaA en ws item /\Yb7 mid ws bs /\YjX pl bs msg item /\
YbB mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->
YdpQ head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
let I:=band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in
(forall sn mid,reached Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid ->
I en ->I mid) ->I en ->I z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved)Outer KeyEnd EndBuf I ProtectPrefix Ie.
pose proof(ProtectPrefix sn mid Site Frame K Ch Ms Pre Gm Ie)as Im.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(YeD input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0 & Empty0).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & ParentFrame & _).
assert(Arms:forall t o,evaluate(YiG,u)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
I t).
{ intros t o PrefixRun Flow.
destruct(YbES _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)
as(p & v & Name & Which & Seen & Run & FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in *.
assert(Eq:Yl x=Yl u)by reflexivity.
enough(BothEnd:I v)by exact(band_state_frame head v t _ _ _ _ _ _ _ _ _ FrameV BothEnd).
assert(Cell:Yj u child 160=Yj mid child 160).
{ unfold Yj;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z & Ret & Rest)],Which as[(F' & P)|(Z' & P)];try contradiction.
- subst p.
pose proof Parked as(_ & ev & r & par & pr & tag & m & (_ & _ & (empty & Empty) & _) & _).
pose proof Target as(_ & _ & _ & Fr & _ & _ & _ & _ & _ & Act & _).
assert(Me:mapped sn)by(change(mapped(Yl sn));rewrite Frame;exact M).
assert(Ae:YD sn child)by(change(YD(Yl sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))
by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
destruct(Yck6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty(proj1 M)Me
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].

exact(YiIE before en mid x v o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest
M Mm Gm Replay(Ybjz en sn mid child Frame Protect)Parked Target High(eq_trans Eq Shift)
(path_mapped _ _ _ _ M Seen)Name Run Flow Pl Bo Outer KeyEnd EndBuf Im).
- destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(YelR start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(YahC en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
refine(Yijh head x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab
(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo Ready Run Flow Outer KeyEnd EndBuf _).
exact(YheV head mid x _ _ _ _ _ _ _ _ _ parent prev(eq_trans Eq Shift)Outer KeyEnd EndBuf Im).
} }
enough(BothEnd:I last)by exact(band_state_frame head last z _ _ _ _ _ _ _ _ _(eq_sym End)BothEnd).
change(evaluate(Seq YiG YiF,u)=(Some result,last))in Dispatch;
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Body).
+ exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Body Mu)as Mt.
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
exact(YgHB head bs tx msg fence first tab log buf _ Outer KeyEnd EndBuf t last parent _
Mt ParentFrame Ev Dispatch(Arms t None Body(or_introl eq_refl))).
Qed.
End Qc5i.

Module QckK.
Import Qcs Qdj.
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
Import QGw QaKh QbYn Qcvx QcaX Qb4g QaW0 QcKg Qckz QbwU QbYO Qr2 QaIM Q1H Qtj Q4v Qpa Qcvz QTz Qvg Q8y QaRc QY QT Qau Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qh8 Qpf QeD Qc5i QatB Qad7 Qaz QaA QbC QU Qcz QiR Qoc Qjq Qada QTz QbTB Qas.
Definition YebS(start sys head:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:Prop:=
let I:=band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in
forall x en child rec parent prev message rest,
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start x ->
YBl bs pl rows n bo arr tx log buf msg fence first en ->
Yq9 x en child rec parent prev(n2w 2)message rest ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Qcz.finish_body en ->
Ycx bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->YtW en child rec ->
mapped en ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
forall sn post,reached Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,post) ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post ->
I en ->I post.
Theorem YiKP input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys Ybv mid ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
Yl mid=Yl(dec_clock x) ->clock mid<=clock x ->
G mid ->YgG bs pl rows n bo arr tx log buf address msg fence first lo mid ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yek bs tx msg fence first mid ->Yw0 mid msg ->
Yfj mid bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
YebS start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->
let I:=band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in
forall y ep en z result,evaluate(epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv mid YfB ep ->
evaluate(YfB,ep)=(None,y) ->Yl en=Yl ep ->reached YfB ep Qcz.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->I en ->I z.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs Outer KeyEnd EndBuf Deposit I
y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two Ien.
pose proof(path_mapped _ _ _ _ Mstart(Yn _ _ _ _ _ _ Sys Path))as Mm.
change(Yl mid=Yl x)in X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite <-X;exact Mm).
pose proof(YmY bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(Yccj mid x msg(eq_sym X)Clear)as Safe.
destruct(Ybpb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid)
(YiR start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)
Fit Before After Low Addr X Epi Test Same)as(M & Ge & Ce & H & R & Cache & _).
pose proof Bx as(Sep & Bank & Joint).
destruct(YWR start x ep en Bank Test Same H)as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & _ & _ & _ & _ & _ & _ & _ & _ & Cur & _ & _ & Tag & _).
rewrite Cur in Ptr;injection Ptr as <-;rewrite Tag in Two;injection Two as ->.
pose proof(YcLo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(Yeh3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(Ygn x mid en tx msg(Ygl x mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yj x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YaGp x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YgG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws & item & L0 & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base).
exists prior;split;[now exists rn,L0|exact Base]. }
destruct(YcN3 x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(Loc & Match0 & Ex).
refine(Yk40 input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(Yn _ _ _ _ _ _ Sys Here)Flow _ _ Outer KeyEnd EndBuf(Deposit x en child rec parent prev message rest Bx Parked Target Here Loc Match0 Ex M Ge Live Ce)Ien).
{ intros sn post Frame Pre Ret.
destruct(YcN3 x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS & MatchS & ExS).
exact(Ye1q kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart(Yad guestAst _ s0 D)Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(Yek9 input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart(Yad guestAst _ s0 D)Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End QckK.

Module Qc5j.
Import Qcs Qdj.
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
Import QGw QaKh QbYn Qcvx QcaX Qb4g QaW0 QcKg Qckz QbwU QbYO Qr2 QaIM Q1H Qtj Q4v Qpa Qcvz QTz Qvg Q8y QaRc QY QT Qau Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qh8 Qpf QeD Qc5i QatB Qad7 Qaz QaA QbC QU Qcz QiR Qoc Qjq Qada QTz QbTB Qas.
Import QckK QcKA Q7G.
Theorem YfX3 input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
G x ->YgG bs pl rows n bo arr tx log buf address msg fence first lo x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yek bs tx msg fence first x ->Yw0 x msg ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
YebS start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->
Yfsz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Gx L Cx Bx Rx Clear Logs Outer KeyEnd EndBuf Deposit
mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien(ptr & Cur & Tag).
assert(Cut:clock mid<=clock x)by(pose proof(Y4b _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
exact(YiKP input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab
D Mstart Sys(Yn _ _ _ _ _ _ Path Site)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Frame Cut
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)
(Yxi bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame L)
(YiR start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Cx)Bx
(YmY bs tx msg fence first x mid Frame Rx)
(Yccj x mid msg Frame Clear)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame Logs)
Outer KeyEnd EndBuf Deposit fin ep en z result Epi Test At Arm Same Visit Flow Eval ptr Cur Tag Ien).
Qed.
End Qc5j.

Module QdDQ.
Import Qan QaMV.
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
Import QbT QGw Qcud QaCN QaAq Qr2 Qtj QbJ1 Qpa Qamx Qa4q QaG1 Qas QY QT QU Qiu Qqa QaD QbY QQ Qab QJ QaW Qac Qaa QaR QN Qaq QIP Qbo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QZ QatB Qad7 Qaxx Qaz QaA QbC.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem Yi0r(s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(Yh guestFn_set_code)s YiA en /\
mapped en /\G en /\Live en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")len /\
Ya en(strlit "code")ptr /\Ya en(strlit "addr")key /\
(forall a,Yct hp 32 a ->YA hp 32 a) /\
Yanb s en bs tx msg fence first hp /\Yfe s en tx msg /\Yqj s en bs tx msg /\
YjD s en /\Yqz s en pl tx /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(Yb0d s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=Yaa hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(Ymq _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YbCM head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_ & _ & Sfront & _)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L;apply Band;lia).
pose proof(Ydyx s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next
Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(Ybsm s en bs pl rows n bo arr tx log builder msg fence first hp next
(Ypw s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(Ypw en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(fun q L(U:w2n q+8<=w2n tx)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(Yc7 s hp p H Ptr)in Bound;lia].
Qed.
End Hash.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Yapb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).

Context(outer:word 64)(Seed:Yfs head bs outer)(KeyEnd:w2n(YE bs)+64<=w2n log)(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let Q:=(fun x y:state 64 F=>YnR x y bs outer log buf).
Let B:=band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)outer log buf.
Lemma Yg5r x y:
Yqz x y pl tx ->Q x y.
Proof.
intros R a W;apply R;destruct Seed as(_ & _ & Bt0 & Tk);destruct W as[H|[->| ->]];
try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
Theorem Yk9d(s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->B s ->
(forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->
mapped x ->Progress s x hash ->B x ->(forall a,Yct hash 32 a ->YA hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->B x ->Ya x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\B t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Bs0 Publish Account.
destruct(Yi0r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(YdWI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached YiA en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaN _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp /\Q s x).
assert(Next:forall x y,I x ->Step x y /\Q x y ->I y).
{ intros x y(Px & X) (E & Y).
exact(conj(YdWG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(YGc _ _ _ _ _ _ _ X Y)). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(YbPO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Here:forall x,I x ->B x).
{ intros x(((_ & _ & _ & Pass & _) & _) & W);destruct Bs0 as(Rt & BW).
exact(conj(Pass _ Rt)(YGc _ _ _ _ _ _ _ BW W)). }
assert(Pfin:I fin).
{ refine(YcBd en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(Yg5r _ _ Preserved))).
- intros x(((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(Yc9b head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ apply Yg5r;intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite(Yc7 x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px) (Here x Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Here x Px) (Inh key Key)Body Ty)). }
pose proof(Move fin t(YP _ _ _ _ Run M)Back Pfin)as Last;exact(conj(proj1(proj1 Last))(Here t Last)).
Qed.

End Rule.
End QdDQ.

Module QdDR.
Import Qcs Qdj.
Import Qan QaMV.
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
Import QbT QhC Qr2 Qtj Qc1f Qcue Qamx Qc1g Qa9K Qa4q Qas QY QT QU Qan Qap Qnl QaD QbY QQ Qa6 Qab Qai QJ QaW Qcn Qaa QaR QN Qaq QG QdZ.
Import QdDQ Qbz6 QbHe QatB Qad7 QaLo Qaxx Qaz QaA QbC Qi7 QJ3 Qazm Qhk QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yk8Y outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Yapb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let B:=band_state head bs tx msg fence first region outer log buf in
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->YAu s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
(YcL bs key \/Yb4 s bs tx msg fence first key) ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(Yh guestFn_jset)x ->
mapped x ->Progress s x hash ->B x ->YAu x child rec bs tx msg ->
(forall a,Yct hash 32 a ->YA hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\YnR x y bs outer log buf) ->
(forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->B x ->YAu x child rec bs tx msg ->Ya x(strlit "addr")key ->
evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\YnR x y bs outer log buf) ->
Step s t /\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
pose proof(YaN _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YAu x child rec bs tx msg).
{ intros x h((_ & _ & Safe & _ & _ & Replay) & _);exact(Yayq s x child rec bs tx msg Fr Safe Replay Child). }
refine(Yk9d head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor outer Seed KeyEnd Hi Bt s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)B0 _ _).
- intros x y v tab desc h Hit Mx Px Bx.
exact(Publish x y v tab desc h(Yn _ _ _ _ _ _ Path Hit)Mx Px Bx(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Bx Key Run Ty.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Bx Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:YcL bs key \/Yb4 x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yb2 s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(YdPJ input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
pose proof(Ypw x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gx)))as RM.
destruct Bx as(Rt & W);pose proof(YxV _ _ _ _ _ _ Seed W)as Ox.
assert(SB:w2n YF<=w2n bs)by lia.
destruct Ready as[LowKey|Held].
+ destruct Reads as(Cache & Idx & _).
assert(Mode:YdQ x bs tx key).
{ destruct LowKey as[L|H];[exact(Yog x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(YfL x bs tx key Idx Mode)as(Kp & Kb).
exact(proj2(Ya1F input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Yn _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Kp Kb Key Rt Ox KeyEnd Hi Bt)).
+ destruct(YkJ x bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk & Bk).
exact(proj2(YbjP input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Yn _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Tk Bk Key Rt Ox KeyEnd Hi Bt)).
Qed.
End QdDR.

Module QdDS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qr2 QbXy Qas QY QT QU QaD QQ Qab QJ Qac QbW Qie Qim QazE QN Qaq QwO Qar QG Qad QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaNl Qad7 Qaxx QNj Qeu Qaz QZ.
Theorem Ygx2 {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret outer:
let builder:=BuilderKeyBuffer buf in
mapped start ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
List.In off[16;48;64] ->Yj s tx off=Word tab ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached QG.entry_call start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YbT s tx ->Yfs s bs outer ->88<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->
YnR s t bs outer log buf.
Proof.
intros builder Ms(prior & (rn & L & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & Cv) & _)
Before After Field Slot T K V At Run Fields(_ & _ & Bt & Tk)Low KeyEnd EndBuf.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(YbOd s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
destruct(O hp rn H N off Field)as(q & Sq & Tr & Far & _).
assert(q=r)by(apply(Ya6 s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:YaM en next r).
{ apply(YVi en hp next r);[|exact(proj1 Span)].
apply(Yed s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yil s hp r b len Tr Seg).
pose proof(Far log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia. }
rewrite <-Addr in Te.

assert(Above:w2n tx+72<=w2n(Yv r)).
{ rewrite Addr;destruct(YUJ off ltac:(cbn in Field|-*;tauto))as(spec & Tin & _ & Eq);subst off.
exact(Fields spec _ Tin Slot). }
set(X:=fun(b:word 64)n=>b=bs /\n=w2n tx-w2n bs).
assert(Sep:Yat X r).
{ intros b len0 c k[-> ->]Seg;pose proof(Ytj s hp r c k Ready Seg).
unfold YS;lia. }
intros a W.
assert(Bounds:w2n bs<=w2n a /\w2n a+8<=w2n tx /\(w2n a+8<=w2n log \/w2n log+YH<=w2n a)).
{ destruct W as[Hq|[->| ->]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YF4 en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists bs,(w2n tx-w2n bs).
refine(conj Low(conj _(conj _(conj(proj1(YeZ _ r)Sep _ _(conj eq_refl eq_refl))_))));
unfold YA;lia.
- apply Jf;lia.
Qed.
End QdDS.

Module QdDT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXp QdV QaA Qcuk Qr2 Qtj QbXy Qamx Qas QY QT QU Qdl Qqa QaD QQ Qa6 Qab QJ Qac QbW Qjo QaJQ Qim QazE QN Qaq QwO Qar QG Qaz Qx2 Qby QaO Qad Qbm QaT QeE Qcd.
Import Qad7 Qaxx QNj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh3w(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yah bs tx ->
w2n(YE bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
Yfs head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
YnR s t bs root log buf.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf)PL After Bo Arr Floor(Lo & Hi)Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(Yjn s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
intros(_ & _ & Bt & Tk)KeyEnd EndBuf Base a Aw;apply W.
destruct Aw as[A|[->| ->]];try rewrite Yq by lia;lia.
Qed.
Theorem Yh3R(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped s ->G s ->Live s ->w2n log+YH<=w2n tx ->Yah bs tx ->
Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
Yfs head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
YnR s t bs root log buf.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf)After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx(Yv item)key(proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(Yeif s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay(proj2 Slot))
as(r & Addr & Ready & Apart).
rewrite <-Addr in T.
pose proof(YGK s en hp r Entry Ready)as Re.
intros(_ & _ & Bt & Tk)Gap EndBuf Base a Aw.
pose proof(proj2(proj1(proj2 Gs))spec(Yv item)Member(proj2 Slot))as Up.
assert(Above:w2n tx<=w2n(Yv r))by(rewrite Addr;lia).
set(X:=fun(b:word 64)n=>b=bs /\n=w2n tx-w2n bs).
assert(Sep:Yat X r).
{ intros b len c k[-> ->]Seg;pose proof(Ytj s hp r c k Ready Seg).
unfold YS;lia. }
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YF4 en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists bs,(w2n tx-w2n bs).
subst key;destruct Order as(Lo & Hi).
refine(conj Base(conj _(conj _(conj(proj1(YeZ _ r)Sep _ _(conj eq_refl eq_refl))_))));[lia|lia|].
unfold YA;destruct Aw as[A|[->| ->]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yh3C(root:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached QG.entry_call start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yfs head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
YnR s t bs root log buf.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BaseTx & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0 & outer & rws & _ & _ & Id & (_ & Sl & _ & _ & H0 & _ & J & Cap & (Tr & LogO & _) & _) & _).
pose proof(Yc7 s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YaDN QG.entry_call start s t hp log(Yv outer)key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ intros _ _ _ _ q _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:YaM en next outer).
{ apply(YVi en hp next outer);[|exact(proj1 Span)].
apply(Yed s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(Yil s hp outer b len Tr Seg).
pose proof(YHK s hp log outer Tr LogO log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia. }
destruct(YbOd s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L(Yv outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(Ya6 s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(Yu7 en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
intros(_ & _ & Bt & Tk)KeyEnd EndBuf Base a A.
assert(BoundsA:w2n a+8<=w2n tx /\(w2n a+8<=w2n log \/w2n log+YH<=w2n a)).
{ destruct A as[In0|[->| ->]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Ytj s hp outer c k Ready Hit).
unfold YA in Aw;lia.
- apply Jf;lia.
Qed.
End QdDT.

Module QdDU.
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
Import QdDT Qad7 Qaxx.
Import QdV Qc1b Qcui Qb3H QaVp Qb3G Qcuh QbwS Qr2 Qtj Qamx Qa4q QY QT QU QaD QQ Qa6 QJ Qag Qaa QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation clear := (Yh guestFn_destroy_storage).

Theorem Yh33(root:word 64)input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\Yj y tx 32=Yj x tx 32 /\YnR x y bs root log buf in
mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Yah bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
Yfs head bs root ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->
Step s t /\YnR s t bs root log buf.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Seed KeyEnd EndBuf Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
evaluate(Yh guestFn_sk_make,x)=(Some(panSem.Return v),y) ->
w2n(YE bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(Ydnm head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run)as(A & B & _).
exact(conj A(conj B(Yh3w root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run Seed KeyEnd EndBuf Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->Ya x(strlit "k")(YE bs) ->
evaluate(YdR 24 "k",x)=(None,y) ->Write x y).

{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A & B & _).
exact(conj A(conj B(Yh3R root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Seed KeyEnd EndBuf Base))). }
assert(Delete:forall x y v tab key,reached QG.entry_call start(Yh guestFn_jdel)x ->
mapped x ->G x ->Live x ->Yj x tx 32=Word tab ->
Ya x(strlit "t")tab ->Ya x(strlit "key")key ->
evaluate(Yh guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(Ycih start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A & B & _).
exact(conj A(conj B(Yh3C root start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Seed KeyEnd EndBuf Base))). }
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(YbWc input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a C=>eq_trans(Wy a C)(Wx a C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(YP _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(YP _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(YP _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key(Yn _ _ _ _ _ _ Site Hit)Mx Gx Lx(eq_trans Eq Sl)T K Run))).
- exact(Lift s M(conj(YbPO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl(fun _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End QdDU.

Module QdDV.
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
Import QbwS Qr2 Qtj Qamx Qa4q Qas QY QT QDp QCT QU QaD QQ Qab QJ Qac Qag QaDR QN.
Import Qaxx.
Open Scope N_scope.
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).
Local Lemma lookups:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Theorem Yh6K(outer:word 64) (s t:state 64 F)key ret:
mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->YnR s x bs outer log buf ->
Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\YnR x y bs outer log buf) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\YnR x y bs outer log buf) ->
Step s t /\YnR s t bs outer log buf.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\YnR s y bs outer log buf).
assert(Lift:forall x,mapped x ->Step s x ->YnR s x bs outer log buf ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a C)].
exact(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(YYz s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\YnR x y bs outer log buf ->P(Yl y)).
{ intros(Sy & Wy).
pose proof(YaD9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(YP _ _ _ _ Eval Mx)St(fun a C=>eq_trans(Wy a C)(Wx a C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(Yx3 s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a C;now rewrite(f_equal fst E:memory y=memory s)];exact(YaAm head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QdDV.

Module QdDW.
Import Qcs Qdj.
Import Qan QaMV.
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
Import QbKl Qc1c Qc1d QhC QcHY Qcuc Qr2 Qc1e QbGR Qtj Qamx Qc1h Qa9K Qa4q Q9Y QT QU Qan Qap Qnl QaD QbY QQ Qa6 Qai QJ Qcn Qaa QN QG QdZ.
Import QdDR QatB Qad7 QaLo Qaxx Qaz QaA QbC Qas QdDS QdDU QdDV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yk8X outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
let Step:=YOF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Yapb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let B:=band_state head bs tx msg fence first region outer log buf in
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->88<=w2n bs ->
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->YAu s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
(YcL bs key \/Yb4 s bs tx msg fence first key) ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n YF ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Base Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(Yk8Y outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx((Gx & Lx & _) & Hash)Bx _ Q T K V Slot Run _.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
destruct(Ydyz start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(Yexr start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(Ybvw start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact(Ygx2 start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v outer
Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run(proj2(proj1(proj2 Gx))) (YxV _ _ _ _ _ _ Seed(proj2 Bx))Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YKg x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me((Ge & Le & _ & ToEntry & _) & _)Ben Ce Ke Run _.
assert(Keep:forall x,Step en x ->YAu x child rec bs tx msg).
{ intros x(_ & _ & Safe & _ & _ & Replay);exact(Yayq en x child rec bs tx msg Fr Safe Replay Ce). }
refine(Yh6K head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)outer en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Wx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:YcL bs key \/Yb4 x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yb2 en x bs tx msg fence first key ToJournal
(Yb2 s en bs tx msg fence first key ToEntry K0)). }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
destruct(YcGy start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(Yn _ _ _ _ _ _ Sys Here)Eval)as(Gy & Ly & Regions & Records).
destruct(Ybvw start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V(Yn _ _ _ _ _ _ Sys Here)Eval)as(Safe & Replay & Preserved).
split;[|exact(Ygx2 start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v outer
Map Lx Before After ltac:(cbn;tauto)Slot T K V(Yn _ _ _ _ _ _ Sys Here)Eval(proj2(proj1(proj2 Gx))) (YxV _ _ _ _ _ _(YxV _ _ _ _ _ _ Seed(proj2 Ben))Wx)Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YKg x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(Yh33 outer input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map Mx(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site Hit))Gx Lx PL Before After Output Array Floor Order Eval Seed KeyEnd Bt Base).
Qed.
End QdDW.

Module QdDX.
Import Qcs Qdj.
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
Import QhC QcH2 Qae7 Qr2 Qtj QeD Q6g Qamx Qc1i Qa9K Qcja QY QT Qcz Qan Qap QaD QQ Qa6 Qai QJ Qcn Qaa QN QG Qad Qbo QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdDW QatB QbdB Qaxx Qad7 QaLo Qaz QaA QbC Qas QZ.
Theorem Yirb outer input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
let B:=band_state head bs tx msg fence first(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)outer log buf in
Yfs head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B en ->88<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->YAu en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->

returned_deposit s en mid child message ->
B mid.
Proof.
intros D start G Live main B Seed KeyEnd Hi Bt B0 Low Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(YenT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YJ6 _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(Yb2 en x bs tx msg fence first addr Res K)]. }
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(Yc9h start x y rv Map Base(Yn _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:YAu x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(YaJW en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Y6o en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }

assert(Bx:B x).
{ destruct B0 as(Rt & W);split;[exact(Res _ Rt)|].
intros q A0;rewrite <-(W q A0);apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct Seed as(_ & _ & Bt0 & Tk);destruct A0 as[Inside|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
destruct(Yk8X outer input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
Yc3 Yc2 YF rv D Seed KeyEnd Hi Bt Bx Low Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(_ & By).
refine(Y2K head y mid bs tx msg fence first _ outer log buf Seed ltac:(lia)Bt Dom Byte _ _ By).
- intros;now rewrite(f_equal snd Back:globals mid=globals y).
- intros;now rewrite(f_equal fst Back:memory mid=memory y).
Qed.
End QdDX.

Module QdDY.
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
Import QGw QblE QbYb QCJ Q2r Qr2 Qtj Qb9 Qpa Qas QY QT QU QOw Q7q QAU QTF QQO QaKA QZ Qap QaE Qoj QaD Qj8 QQ Qac Qi8 QN Qad Qam Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbdB QatB QaLo QckH Qad7 QaFi QalQ Qaxx Qaz QaA QbC Qa1e QaR.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:Yfs head bs tab)(Bs:88<=w2n bs)(Key:w2n(YE bs)+64<=w2n log)
(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Lemma YfsL(s t:state 64 F)child:
YG child ->YLC s t child ->I s ->I t.
Proof.
intros Fr C B0;pose proof C as(Keys & D & B & _).
refine(Y2K head s t bs tx msg fence first region tab log buf Seed ltac:(lia)Bt D B _(Y6p s t child Fr C)B0).
intros;now rewrite Keys.
Qed.
Lemma YfsO(s t:state 64 F):
w2n msg+176<=w2n packet ->G s ->Live s ->Yb1 s t bs tx msg fence first ->YHF s t log ->I s ->I t.
Proof.
intros Fit Gs Ls Pres Pass(Rm & Km).
pose proof(YxV _ _ _ _ _ _ Seed Km)as Em.
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(YeCG s t bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)_ tab buf
Ls(proj2(proj1(proj2 Gs)))Order Bs ltac:(lia)Hi Bt Em Rm Pass)as K.
exact(conj(Pres _ Rm)(YGc _ _ _ _ _ _ _ Km K)).
Qed.
Theorem YhXr(s en z h last t:state 64 F)child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
I s ->I t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Is.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(YbNC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Yb8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).
destruct(Yarn h u Mh Restore)as(e & w & E & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }

exact(YfsL u t child Fr Change(YfsO h u Fit Gh Lh Pres Pass(YfsL s h child Fr Fee Is))).
Qed.
End Handler.
End QdDY.

Module QdDZ.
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
Import QGw QaFi QaHy Qab5 Qr2 Qtj Q45 Qb9 Qpa Qas QY QT QU Qjq Qcz QZ Qap QaE QaD QQ QJ Qac QaR QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.



Definition returned_deposit {F}(s en mid:state 64 F)child message:Prop:=
Yj en child 160=panSem.Word(n2w 0) /\
exists d done rv,reached finish_body s(Yh guestFn_create_finish)d /\
Ya d(strlit "child")child /\Ya d(strlit "msg")message /\Yl d=Yl en /\
evaluate(Yh guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\Yl mid=Yl done.

Import QdDY QatB QckK Qad7 Qaz QaA QbC.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).


Context(tab:word 64)(Seed:Yfs head bs tab)(Bs:88<=w2n bs)(Key:w2n(YE bs)+64<=w2n log)
(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Theorem Yiq4(s en mid:state 64 F)child message empty:
code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s Yco en ->Ya en(strlit "kind")(n2w 2) ->
Ya en(strlit "child")child ->Ya en(strlit "msg")message ->
evaluate(Yco,en)=(None,mid) ->
I en ->returned_deposit s en mid child message \/I mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Ien.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(Ydpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
exact(YfsO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt
en mid Fit Ge Le Pres Pass Ien). }
destruct(YaqP _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhXr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt
en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Ien).
Qed.
End Prefix.
End QdDZ.

Module Qc5k.
Import Qcs Qdj.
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
Import Qpf QcH QJf QjB Qcux QcJG QcaQ Qae7 Qh0 Qr2 QvN Qtj Qada Qafz QeD Qpa QTz Qa9K Q9Y Q8L Qvg Qas QY QT Qah Qjq Qcz Qan QaE QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qmd QdZ.
Import QaS.
Import Qcki Qp7.
Import QcJH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdDX QckK QdDZ QatB Qad7 Qaz.
Theorem YfsB input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Yfs head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
w2n msg+176<=w2n packet ->w2n tx+72<=w2n address ->
YebS start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab.
Proof.
intros D start G Live main Map Base Sys Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Seed Bs KeyEnd Hi Bt Fit Addr
before s child rec parent prev message rest Bx
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Path Loc Msg _ M Gs Ls _ en mid Site Frame K Ch Ms Pre Gm Is.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(YPm s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YAu s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(Yayq s en child rec bs tx msg Fc(YKg s en(Ymc s en Frame))
(Yx8 s en bs tx msg Frame)Child)as Ce.
assert(Loce:Ycx bs tx msg fence first en child)by exact(YfS bs tx msg fence first s en child Frame Loc).

pose proof(band_state_frame head s en _ _ _ _ _ _ _ _ _ Frame Is)as Ie.
pose proof Stack as(_ & _ & (empty & Empty) & _).
assert(Ae:YD en child)by(unfold YD;now rewrite Gl).
destruct(Yiq4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs KeyEnd Hi Bt
s en mid child message empty(proj1 M)Me Ge Le Fit Before After ltac:(lia)Addr Fc Ae ltac:(now rewrite Gl)
Site K Ch Ms Pre Ie)as[Ret|Done];[|exact Done].
exact(Yirb tab input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Seed KeyEnd Hi Bt Ie Bs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi Ret).
Qed.
End Qc5k.

Module Qc5l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbpB Qkh QbwD QcH QGw Q2Q QDj Qaht QbpG QauF QaIM Qf3 Qbii Q1H QaeS QhR QEj Qazo Qpx Qart Qbzy Qa8v QbrD Q4v Qbue QbzN Qa4o QbrE Qbnu QblL QaBZ Qbnv QbrC QanK QbpE Qbud Qbrs QbwP Qvg Q8y QaQy QbwX QdA Qas QY QT Qau QR6 Qel Qgw Qjf QeJ Qan QcK QaK QZ Qa1 Qca QaE Qaj QuH QaD Qpb QhE Qp1 QQ Qbp QqM Qab Qai QJ Qac Qaa QN QG Qaz Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.

Import QcKs QbHf QatB Qad7 Qaz QaN.
Import ListNotations.
Theorem YhGD input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT s tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first region tab log buf s ->
band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold YD in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
intros Seed KeyGap LogBuf EndBuf Old.
exact(YhGC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 head region tab buf
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Old LiveRows Fetch Call).
Qed.

Theorem Yfs0 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT x tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yek bs tx msg fence first x ->
Yfs head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
Yafa[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->
Yafa[93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Seed KeyGap LogBuf EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.eq_dec(w2n op)71)as[Hit|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[congruence|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaH _ _ _ _ Site)as Clock.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhGD input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor _ Before After
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)Seed KeyGap LogBuf EndBuf Ia).
change(YbT(Yl en)tx);rewrite Eq;exact Fields.
Qed.
End Qc5l.

Module QcKB.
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
Import QN QZ QY Qap Q8r.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QTV.
Import QeX Qf7.
Import Q9E QaR Qar QfB Q9B QaG.
Import QGm Qavd QaxW QQd QdL Qa9 QdN Qgf Qm4 QgW Qcj QA6 QeE QbW QaA Qaq QaO QU Qcd QbA.
Import ListNotations.

Import BBCopy Qig QcH Qakg Qqx QaDT Qavd QbJZ QaKF QaBF QiF QvN Qvg Qas QT Qah QcK QaK QaD QdL QQ QaQ Qbp Qab Qai QJ Qaa QN QG Qad.

Import Qaz Q8s QSr QatB QaLo Qaxx Qa1e Qad7 QeJ Qug.

Lemma YfsI {F}(s:state 64 F)ev rec l bs tx msg fence first hp region:
Ycp s ev rec ->Yj s ev 88=panSem.Word l ->
Yjs s bs tx msg fence first ev ->
YZ s bs tx msg fence first region ->Yo s hp ->
YFi s ev l hp(fun a=>w2n a+8<=w2n tx \/YaOb s hp bs tx msg region a).
Proof.
intros(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l0 & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _)L Res Lay Hs.
rewrite L in Slot;injection Slot as <-.
pose proof(Ybfc s hp bs tx msg fence first region Lay Hs)as Below.
pose proof Lay as(h0 & os & fs & wm & Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & _).
unfold Yo in Hp,Hs;rewrite Hs in Hp;injection Hp as <-.
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hs|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;assert(B:w2n a+8<=w2n hp)by(destruct A as[LowA|Look];[lia|exact(Below a Look)]).
split;[exact B|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & owns & Rt & O).
destruct A as[LowA|(old & fresh & warm & L1 & L2 & L3 & Gr & A)];[lia|].
destruct(YaZf s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YZk s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YZk s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YZk s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.

Theorem YhGk start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab:
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n(YE bs)+64<=w2n tx ->
log_ready s bs tx msg fence first ->Yfs head bs tab ->w2n buf<=w2n tx ->
band_state head bs tx msg fence first owns tab log buf s ->
band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready Seed EndBuf(Group & Old).
pose proof Group as(hp & os & fs & wm & H & _ & _ & Bt & _).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YfsI s ev rec l bs tx msg fence first hp _
(proj1(proj1(proj2 X))) (proj2(proj2(proj2 X))) (Ready ev E)Group H)as Storage.
destruct(Yub s ev Buf Arena(Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(Y3N start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- apply(YaDG s t bs tx msg fence first hp top _ Group H Pt Al Span Bs Ts Dom Byte).
intros o f w O F0 W G a A;apply Keep;right;exists o,f,w;auto.
- apply(YGc head s t bs tab log buf Old).
intros a A;apply Keep;left.
destruct Seed as(_ & _ & BaseTab & Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.

Import QaWZ QbHf Qa1 Qca Qac.
Lemma YfsX start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab:
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n(YE bs)+64<=w2n tx ->
log_ready x bs tx msg fence first ->Yfs head bs tab ->w2n buf<=w2n tx ->
Yafa[93;160;161;162;163;164]head x y bs tx msg fence first owns tab log buf ->
Yafa[93]head x y bs tx msg fence first owns tab log buf.
Proof.
intros main M Base U P Root Path At Time Funding Low Ready Seed EndBuf(Fin & Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.le_gt_cases 160(w2n op))as[L|L];[destruct(N.le_gt_cases(w2n op)164)as[R|R]|].
- assert(Rdy:log_ready en bs tx msg fence first).
{ intros ev E l data cap Slot Data Cap Small LowD.
destruct(Ready ev E l data cap Slot Data Cap Small LowD)as(Away & region & Rt & O).
split;[exact Away|exists region;split;[exact(YUd x en bs tx msg fence first region eq_refl Rt)|exact O]]. }
exact(YhGk start sys head en u lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo owns tab
M Base U P Root Path(Yn _ _ _ _ _ _ At Site)Time Funding(conj L R)Fetch Call Low Rdy Seed EndBuf Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other |- *;intuition lia)Call End Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other |- *;intuition lia)Call End Ia).
Qed.
End QcKB.

Module Qc5m.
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
Import QaA QaLo QckH Qa1e QcH Qr2 Qad7 Qtj Qaxx Qb9 Qpa QaRe Qas QY QbC Qa1 Qbj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qac QbW QcP QqQ QaR QN Qar Qaz QqW QaBk Qcb.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition cache_safe_row {F}(last:state 64 F)row:=
forall ws item,YaA last ws item ->Yat(YV row)item.
Lemma YhGf {F}(s t:state 64 F)bs tx msg fence first owns buf:
YZ s bs tx msg fence first(band_owns owns bs buf) ->
memory t=memory s ->YeL t bs(YBB buf).
Proof.
intros(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & _ & _ & G & _)
Mem hp items B Ready q I b n Seg.
destruct(Ybnm s t bs _ _ _(fun _ _=>ltac:(unfold Yj;now rewrite Mem))B O q I)as(r & Ir & E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R & Apart).
assert(r=q).
{ rewrite <-(Yqh s h r R),<-(Yqh t hp q(YaO t hp q(Ready q I))),E.
unfold YAQ,YMC,Yj;now rewrite Mem. }
subst r;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.

Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X /\YnR head x bs tab log buf).

Theorem YfsC endrun ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->88<=w2n bs ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->
w2n buf<=w2n tx ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Yfs head bs tab ->YaR head bs tx msg fence first X ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->G x /\L x) ->
(forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<clock y ->
I x ->I y) ->
YnR head endrun bs tab log buf /\YeL endrun bs(YBB buf).
Proof.
intros Mh Run Time Fit Low Key Hi Bt After Addr Seed Tables Ready Step.
assert(Prefix:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->I x).
{ intros x P;induction P as[|a b P IH On Iter];intros Again Lt.
- split;[exact(Ya1 head(YcY head)bs tx msg fence first eq_refl X(YAW head bs tx msg fence first X Tables))|intros u _;reflexivity].
- pose proof(evaluate_clock _ _ _ _ Iter)as T;change(clock b<=clock a-1)in T.
exact(Step a b P On Iter Again Lt(IH On ltac:(lia))). }
destruct(YbRE head endrun ret(proj1 Mh)Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Gx & Live).
destruct(Prefix x Pr On ltac:(lia))as(Rt & Words).
pose proof(path_mapped _ _ _ _ Mh(Ycf head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply Yxi;[exact Frame|exact Live]).
assert(Rm:YZ mid bs tx msg fence first X)by exact(Ya1 x mid bs tx msg fence first Frame X Rt).
assert(Km:YnR head mid bs tab log buf)by(change(YnR head(Yl mid)bs tab log buf);rewrite Frame;exact Words).
pose proof(YxV _ _ _ _ _ _ Seed Km)as Em.
pose proof Em as(_ & _ & Td & Tk).
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit ltac:(lia)After ltac:(lia)Addr Epi)as((_ & Pres) & _ & _ & _ & Pass).
assert(Order:w2n tx<=w2n packet+96)by(destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Gap & _);lia).
pose proof(YeCG mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf
Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
assert(Mem:memory endrun=memory ep)by exact(eq_trans(f_equal(@memory _ _)End)(YMG ep fin Root)).
split.
- intros u H;rewrite Mem,(K u H);exact(Km u H).
- exact(YhGf ep endrun bs tx msg fence first _ buf(Pres X Rm)Mem).
Qed.
End Driver.
End Qc5m.

Module Qc5n.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHc QT Q7G QaE Qbna QaM QbG0 QaQ Qai Qbm9 QeG Qaf QagQ QJ Qcl Qft Qaa QN QG QZd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YhGh input ctxt s0 k lower sys after tailfin launch launched child head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->reached Ycq launch driver head ->
lower<=clock launch ->
exists post,evaluate(preparation,after)=(None,post) /\reached Yax after prepared post /\
lower<=clock post /\(forall a,w2n a<scratchStart ->memory head a=memory post a).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
pose proof(YN _ _ Cs _ _ At)as Ca.
destruct(YaU1 after head Ca(Yn _ _ _ _ _ _ Visit Head))as(x & Site).
destruct(YaQG after x Ca Site)as(post & E).
assert(R:reached Yax after prepared post).
{ change(reached(Seq panLang.Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact E].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq panLang.Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq preparation prepared,after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,E in Run.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)
as(u & z & Path & V & _ & Actual).
assert(u=launch)by exact(YaSs sys u launch Cs(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ R V))(Yn _ _ _ _ _ _ At Visit)).
subst u.
assert(Un:YC QG.entry_call start(lower+1))
by(intros p y f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p y f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Root At)as G.
assert(T:lower<=clock post)by(pose proof(Y4b _ _ _ _ V);lia).
destruct(YayC input ctxt s0 k lower post launch D Un Pn(Yn _ _ _ _ _ _ G R)T Path)as(_ & Words).
destruct(Yb2i input ctxt s0 k lower launch launched child D Un Pn(Yn _ _ _ _ _ _ G Visit)Time Active Call)
as(en & mid & rv & h & last & out & Entry & In & Init & H & From & Drive & End & Saved).
pose proof(Yn _ _ _ _ _ _ At Visit)as L.
assert(h=head)by exact(YVj sys h head Cs(Yn _ _ _ _ _ _ L H)(Yn _ _ _ _ _ _ L Head)).
subst h;exists post;split;[exact E|split;[exact R|split;[exact T|]]].
intros a A;exact(eq_trans(Saved Quiet a A)(Words a A)).
Qed.
End Qc5n.

Module Qc5o.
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
Import QbSJ Qa1e Qaxx Qbb QY QZ QbW QaR QN Qar QaO QqW QaBk Qcb Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition YebT {F}(s:state 64 F)bs buf:=
forall t:state 64 F,(forall x,w2n x<scratchStart ->memory t x=memory s x) ->YeL t bs(YBB buf).

Lemma YgZU {F}(s:state 64 F)bs tx msg fence first owns buf:
YZ s bs tx msg fence first(band_owns owns bs buf) ->YebT s bs buf.
Proof.
intros(h & os & fs & ws & _ & _ & Lim & Bf & Tf & Fm & Mf & Top & _ & _ & O & _ & _ & G & _)
t Mem hp items B Ready q I b n Seg.
change(w2n Yy)with scratchStart in Lim.
assert(Same:forall spec,List.In spec(block_rows++[YaC]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)).
{ intros spec J;pose proof(YbbO spec J).
unfold Yj;apply Mem;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Ybnm s t bs _ _ _ Same B O q I)as(r & Ir & E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R & Apart).
assert(Hi:w2n(Yv r)+88<=w2n Yy).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((HR & NR & OR) & _) & _);lia. }
assert(q=r).
{ rewrite <-(Yqh t hp q(YaO t hp q(Ready q I))),<-E.
rewrite(YdPl s t 0 Yy(Yv r)ltac:(lia)Hi).
- exact(Yqh s h r R).
- intros x _ L;change(w2n Yy)with scratchStart in L;apply Mem;lia. }
subst q;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End Qc5o.

Module Qc5p.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaLo Qc5n Qc5o Qad7 Qaxx QT QZ QaE QaQ Qai QeG QJ Qac Qcl Qft QN QG Qaz QqW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem YfsD input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->reached Ycq launch driver head ->
lower<=clock launch ->Yl tailfin=Yl endrun ->
w2n(YE bs)<=w2n buf ->w2n buf<=scratchStart ->Yfs after bs tab ->
(forall post,evaluate(preparation,after)=(None,post) ->
lower<=clock post ->YnR after post bs tab log buf /\YebT post bs buf) ->
(Yfs head bs tab ->YeL head bs(YBB buf) ->
YnR head endrun bs tab log buf /\YeL endrun bs(YBB buf)) ->
YnR after tailfin bs tab log buf /\YeL tailfin bs(YBB buf).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time Back Key Hi Seed Prep Drive.
destruct(YhGh input ctxt s0 k lower sys after tailfin launch launched child head
D U P Root At Run Visit Call Active Quiet Head Time)as(post & E & R & T & Keep).
destruct(Prep post E T)as(K & S).
assert(H:YnR after head bs tab log buf).
{ apply(YGc after post head bs tab log buf K).
destruct Seed as(_ & _ & Bt & Tk).
intros x W;apply Keep;destruct W as[A|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt buf);lia);lia. }
pose proof(S head Keep)as Snap.
destruct(Drive(YxV _ _ _ _ _ _ Seed H)Snap)as(End & Rows).
change(YnR after(Yl tailfin)bs tab log buf /\YeL(Yl tailfin)bs(YBB buf)).
rewrite Back;exact(conj(YGc after head endrun bs tab log buf H End)Rows).
Qed.
End Qc5p.

Module QcvM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbT QdV Qtl QbX Qcp QT Qah QU Qau Qaj QaI QahR QQ QNJ Qx0 Qai Qbn QJ QaW Qwx Qac QaS QfL Qui Qbs QuF QN QG Qaz QaO Qev QjX Qad Qdk QaT Q4H.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem YhGl input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
Ya st(strlit "addr")target /\w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\YaV st bs pl rows n bo arr tx log builder /\
Ya sys(strlit "target")target /\Yo sys tx /\(112<=w2n tx ->block_prefix_frame sys st tx) /\
(exists ct lim,YrV st tx ct lim /\w2n tx+72<=w2n ct /\YaG(w2n lim)(globals st)) /\
exists result,Yl result=Yl last /\YayU sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
destruct(Yb9r input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M(Yad _ _ _ D)At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YbPu _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:YaV second bs pl rows n bo arr tx log builder)
by(change(YaV(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Ybus second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post & Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(YcW second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaN _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.

assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yo second hp).
{ change(Yo(Yl second)hp);now rewrite Entry. }
pose proof(Yd24 start sys mid mark after second st target lower owner hp M
(Yad _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
pose proof SecondOwner as Ts2;pose proof SecondHeap as Hp2.
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct & limit & Row & Gap & Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yao(strlit "ts")setter_member(proj1(YaMv _(or_introl eq_refl))) (YdR 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YzJ st owner ct limit code_row).
{ apply(YcWr second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold YkQ;lia|change(Yaj(Yl second)owner 8 src);rewrite Entry;exact Src|change(YGA(Yl second)frontier src 20 24);rewrite Entry;exact Live|change(YzJ(Yl second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaG(w2n limit)(globals st)).
{ apply(YdFF(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
pose proof Gs as(h0 & os & fs & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite SecondOwner in T0;injection T0 as <-.
split;[exact Target|split;[exact(proj1 Old)|split;[exact(proj2 Old)|split]]].
- exists ct,limit;split;[exact(conj TsS Rs)|split;[lia|exact Credit]].
- exists result;exact(conj Final Cont).
Qed.
End QcvM.

Module QdD0.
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
Import QbT Qad7 Qaxx Qbb QY QT QU QZ QQ Qa9 QbW QgA QN Qaq Qar Qfv Qaz QaO QqW QaBk Qad Qbm Qcb Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YkuK {F}(s t:state 64 F)hp(owns:word 64->N->Prop)bs tab log buf pre r key value ret:
List.Forall2(YaP s bs)block_rows pre ->
YaP s bs YaC r ->
YdC s hp owns(pre++[r]) ->List.NoDup(map Yv(pre++[r])) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns bs 80 ->Yfs s bs tab ->YeL s bs(YBB buf) ->
w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n hp ->
(forall cell,Yct key(Yas r)cell ->exists b n,owns b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YnR s t bs tab log buf /\YeL t bs(YBB buf).
Proof.
intros Pre R Gr ND Bounds Bs Seed R0 Key Log End Query Fit Ptr Al Hi M T K V Run.
pose proof Seed as(Slot & _ & Bt & Tk).
destruct(Bounds _ _ Bs)as(L & _ & H).
pose proof(w2n_lt hp)as Cap.
pose proof(YaTo buf ltac:(lia))as Eq.
assert(Bind:List.Forall2(YaP s bs)(block_rows++[YaC])(pre++[r])).
{ apply List.Forall2_app;[exact Pre|constructor;[exact R|constructor]]. }
pose proof(R0 hp _ Bind(fun q I=>proj1(proj1 Gr q I)))as Gap.
set(X:=YOL owns(YE bs)(YBB buf)).
assert(Bx:forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|[-> ->]];[exact(Bounds b n O)|unfold Yc5;lia]. }
destruct(Yapa s t hp X pre r[]key value ret
(Yesl s hp _ _ _ _ Gr Gap)ND Bx
ltac:(intros a Q;destruct(Query a Q)as(b & n & O & C);exists b,n;split;[left;left;exact O|exact C])
Fit Ptr Al Hi M T K V Run)as(top & arrays & _ & _ & _ & Gt & Keep).
split.
- intros a[Inside|[Handle|Root]].
+ apply(Keep(YE bs)(Yc5(YE bs)(YBB buf)));
[left;right;auto|unfold YA,Yc5;lia].
+ subst a;apply(Keep bs 80);[left;left;exact Bs|unfold YA;rewrite Yq by lia;lia].
+ destruct(Ybg s bs block_rows pre(Build_record_table 32 20 24 32)
Pre ltac:(right;right;right;left;reflexivity))as(l & q & u & P & ((_ & Q) & _)).
change(Yj s bs 32=Word(Yv q))in Q.
rewrite Slot in Q;injection Q as A.
subst a;apply(Keep tab 88).
* right;exists q;split;[rewrite P,List.app_nil_r;apply in_elt|left;auto].
* unfold YA;rewrite Yq by lia;lia.
- assert(Same:forall spec,List.In spec(block_rows++[YaC]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)).
{ intros spec In;pose proof(YbbO spec In)as O.
unfold Yj;apply(Keep bs 80);[left;left;exact Bs|].
unfold YA;rewrite Yq by lia;lia. }
intros h xs BindT Ready q I c k Seg.
destruct(Ybnm s t bs _ xs _ Same BindT Bind q I)as(i & Ii & Ai).
assert(Member:exists m,List.In m(pre++[Ydt r arrays]) /\Yv m=Yv q).
{ apply in_app_or in Ii as[Ip|[<-|[]]].
- exists i;split;[apply in_or_app;left;exact Ip|exact Ai].
- exists(Ydt r arrays);split;[apply in_or_app;right;left;reflexivity|exact Ai]. }
destruct Member as(m & Im & Am).
destruct(proj1 Gt m Im)as(Rm & Apart).
assert(E:q=m)by exact(Ya6 t h top q m(YaO t h q(Ready q I))
(YaO t top m Rm)(eq_sym Am)).
subst q;exact(Apart _ _ c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QdD0.

Module QdD1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QdD0 Qad7 Qaxx Qbb QT QU QlY Qb5 QQ Qrx Qa9 Qbn Qac QN Qar Qaz QqW Qad Qbm.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma YhGm {F}(s t:state 64 F)bs pl rows n bo arr tx ownerLog builder addr ret tab log buf:
mapped s ->YaV s bs pl rows n bo arr tx ownerLog builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yfs s bs tab ->YeL s bs(YBB buf) ->
w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->
YaV t bs pl rows n bo arr tx ownerLog builder /\
YnR s t bs tab log buf /\YeL t bs(YBB buf).
Proof.
intros M G Low High Addr Run Seed R0 Key Log End.
split;[exact(proj1(Ya6e s t bs pl rows n bo arr tx ownerLog builder addr ret M G Low High Addr Run))|].
destruct G as(hp & old & fresh & H & Al & Max & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre & tail & Pre & Last & ->).
inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
destruct(Yoj s t bs(Yv r)ret(proj1 M)Bs(proj1 Br)Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
set(X:=Yda(Ybp bs pl rows n ownerLog bo arr builder tx)tx).
assert(Sub:YdC s hp X(pre++[r])).
{ split.
- intros q I;exact(proj1 Gr q(in_or_app _ _ _(or_introl I))).
- intros q p I J;exact(proj2 Gr q p(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
assert(Bx:X bs 80)by(left;left;auto).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(proj1(proj2 Br))as W;change(Yas r=20)in W.
assert(Call:forall x:state 64 F,Yl x=Yl s ->
Ya x(strlit "t")(Yv r) ->Ya x(strlit "key")addr ->Ya x(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return rv),fin) ->
YnR x fin bs tab log buf /\YeL fin bs(YBB buf)).
{ intros x E A B C D.
refine(YkuK x fin hp X bs tab log buf pre r addr(n2w 1)rv _ _ _ Unique Bounds Bx _ _ Key Log ltac:(lia)
_ ltac:(rewrite W;lia)_ Al Max _ A B C D).
- change(List.Forall2(YaP(Yl x)bs)block_rows pre);rewrite E;exact Pre.
- change(YaP(Yl x)bs YaC r);rewrite E;exact Br.
- change(YdC(Yl x)hp X(pre++[r]));rewrite E;exact Sub.
- change(Yfs(Yl x)bs tab);rewrite E;exact Seed.
- change(YeL(Yl x)bs(YBB buf));rewrite E;exact R0.
- rewrite W;exact(Yxd bs pl rows n ownerLog bo arr builder tx addr 20 Low High Fit).
- change(Yo(Yl x)hp);rewrite E;exact H.
- change(mapped(Yl x));rewrite E;exact M. }
destruct(Call en Entry T K V Body)as(Fr & R).
split.
- intros a P;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Fr a P).
- change(YeL(Yl t)bs(YBB buf));rewrite Exit;exact R.
Qed.
End QdD1.
