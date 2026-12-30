From Candidate Require Import ProofBatch0098 ProofBatch0096 ProofBatch0100 ProofBatch0084 ProofBatch0057 ProofBatch0006 ProofBatch0000 ProofBatch0058 ProofBatch0070 ProofBatch0056 ProofBatch0121 ProofBatch0067 ProofBatch0014 ProofBatch0002 ProofBatch0007 ProofBatch0022 ProofBatch0063 ProofBatch0036 ProofBatch0035 ProofBatch0089 ProofBatch0090 ProofBatch0045 ProofBatch0046 ProofBatch0024 ProofBatch0122 ProofBatch0039 ProofBatch0012 ProofBatch0025 ProofBatch0123 ProofBatch0013 ProofBatch0054 ProofBatch0086 ProofBatch0092 ProofBatch0081 ProofBatch0003 ProofBatch0009 ProofBatch0004 ProofBatch0120 ProofBatch0018 ProofBatch0023 ProofBatch0077 ProofBatch0062 ProofBatch0001 ProofBatch0080 ProofBatch0040 ProofBatch0047 ProofBatch0103 ProofBatch0011 ProofBatch0085 ProofBatch0097 ProofBatch0111 ProofBatch0114 ProofBatch0101 ProofBatch0034 ProofBatch0055 ProofBatch0083 ProofBatch0021 ProofBatch0059 ProofBatch0091 ProofBatch0069 ProofBatch0051 ProofBatch0094 ProofBatch0076 ProofBatch0072 ProofBatch0053 ProofBatch0073 ProofBatch0082 ProofBatch0074 ProofBatch0052 ProofBatch0095 ProofBatch0093 ProofBatch0118 ProofBatch0010 ProofBatch0064 ProofBatch0066 ProofBatch0110 ProofBatch0108 ProofBatch0065 ProofBatch0044 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0107 ProofBatch0106 ProofBatch0102 ProofBatch0060 ProofBatch0043 ProofBatch0041 ProofBatch0037 ProofBatch0005 ProofBatch0099 ProofBatch0071 ProofBatch0109 ProofBatch0032 ProofBatch0078 ProofBatch0088 ProofBatch0038 ProofBatch0029 ProofBatch0049 ProofBatch0026 ProofBatch0068 ProofBatch0028 ProofBatch0075 ProofBatch0020 ProofBatch0019 ProofBatch0104.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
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
Import Q3h Qxo Qee QPD Qx7 Qb5 QY QT Qpg Qkh Qnm QPi Qb0 QaJ QZ Qap QbU QAU Qf1 QbK QaU Quu Qrs QpP Qsi QQ QbS QjI Qab QcMT Q7V Q0I Qai Qaf Qao QJ Qac Qah QcPI QcOj Qaa QaI QN QkC QG Qam QPe QiK Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFS input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeC 241)e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->Yj fin msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
destruct(Ysb a u e x fin Yb0 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
destruct(YeX x ev rec(proj1(proj1 Live)))as(sp&Spen&SpLo&SpRec).
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yi7o input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _ Order(proj1 Range)(proj2 Range)Arg Ien Spen(proj1 Fe)ltac:(lia))as(_& (Keep&_) &_).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiFT input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->forall x p ls rt r z,reached(YeC op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YQV f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiDx input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiFR input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiFS input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcPJ.
Module QcPK.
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
Import QY QT Qb0 Qap QbU QbK QEr QaU Q8y QQY QpP QaN QQ QjI Qbk Qab Qpa Qao QJ Qbu Qah QcOL QVx Qk7 QN QG QkJ Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YiFU base off(start e t:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall pre rr,evaluate(YdM(Yi f0),e)=(rr,pre) ->YaX rr ->launch_cell e ev rec base off pre) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi f0,e)=(r,t) ->Yaf r ->
(forall en mid flag,reached(Yi f0)e(Yi guestFn_generic_call)en ->rjbL e ev rec en ->Ymd en ->evaluate(Yi guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->Yj mid base off=Yj en base off) ->Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(YdM(Yi f0),e)=(None,pre) ->Yy pre=Yy en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre&Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(YfSq op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+unfold Yj;now rewrite(f_equal(@memory 64 _) (One Success):memory t=memory mid).
+pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyx en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_&Bm).
assert(Sp:Yaz post ev rec)by exact(Yep mid post ev rec(f_equal(@Yy HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(YiCj post ev rec base off Fe Gap Sp Loc)as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Fp:memory post=memory mid).
exact(YfAr _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfSr op _ e t err Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&Inner&Qg&Throw&End)].
+exact(proj2(PrefixCells t _ Early eq_refl)).
+destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold Yj;now rewrite(f_equal(@memory 64 _)End:memory t=memory mid).
Qed.
Theorem YiFV base off(start e t:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(launch_cell e ev rec base off)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi f0,e)=(r,t) ->Yaf r ->
(forall en mid flag,reached(Yi f0)e(Yi guestFn_generic_call)en ->rjbL e ev rec en ->Ymd en ->evaluate(Yi guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->Yj mid base off=Yj en base off) ->Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(YiFU base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(YiCo base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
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
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QY QT QU QbRM Qe5 Qb0 QaJ Qap QbU QbK QaU QQY QpP QQ QjI Qbk QaE Qpa QbES Qao QJ Qbu Qac Qah QcNP QcOL QcPK QVx Qk7 Qil Qaa QN QG Qat Qd3 Qgx Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YiFW base off(start s t:S)ev rec op:
(op=244 \/op=250) ->panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQ7 ev base off ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ s(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ s(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(launch_cell e ev rec base off)site f args) ->evaluate(YA,s)=(None,t) ->
(forall h en mid flag,reached YA s(Yi guestFn_generic_call)en ->quiet_path s en ->Yy h=Yy s ->rjbL h ev rec en ->Ymd en ->evaluate(Yi guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->Yj mid base off=Yj en base off) ->Yj t base off=Yj s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(YiN YA s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(YgBU op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w op)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(YiCj s ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YetB _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YiFV base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(Yn _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(YfZJ _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YiFV base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(Yn _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(Yfz6 start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yep t' z ev rec MGz St)as Sz.
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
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
Import Qb5 QY QT Qpg Q8d QPi Qb0 QaJ QZ Qap QbU QVD Qrs QQY Qsi QQ QjI Qai Qao QJ Qbu Qac Qk7 QaI QN QG QAs QEs QiK QcO0 Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFX input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(Yi3Y e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At(Ix&Ptr)Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(Yi6f a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(YdM(Yi f0))e site x1 ->QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->Yfzh rec(set_locals ls1(dec_clock x1)))by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+exact(YgBa input ctxt s0 k lower a u e e ev rec Yhd(Yi f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+rewrite<-Ptr;unfold Yj.
apply(YiBz _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yi6d input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz&Slot).
exact(conj Iz(eq_trans Slot Ptr)).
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
Import Qb5 QY QT Qpg Q8d QPi Qb0 QaJ QZ Qap QbU QVD Qrs QQY Qsi QQ QjI Qai Qao QJ Qbu Qac Qk7 QaI QN QG QAs QEs QiK QcO0 Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QpP QaU QcOL QTG QaR QcPL QcPM QcPC Qab QbK Qaj QcNR QcMC QbS Qbk Qd3 Qaa.
Definition YiFY {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->Yl e=Yl a ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->forall x p ls rt r z,reached(YdM(Yi f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z msg 32=Yj x msg 32.
Lemma YiFZ base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->
((base=ev/\off=112) \/
(base=msg/\off=32/\Yhz4 a msg/\
(exists owns,Y7 a bs tx msg fence first owns) /\YiFY a ev rec msg)) ->Yj u base off=Yj a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6e input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBa input ctxt s0 k lower a u e e ev rec Yhd(Yi f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:YQ7 ev base off).
{ destruct Mode as[Ptr|(-> & -> &Root&_)];[left;exact Ptr|right;exact(Yhz6 a msg Root)]. }
refine(YiFW base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> &_&_&Writer)].
2:{ intros x p ls rt r z At(Ix&Slot)Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(YiFX input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiFB base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(YiAT input ctxt s0 k lower en mid ev rec D(Yn _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Run))Run)as(child&cr&cm&_&_&_&_&_&_&_&RootKeep&Parent&_).
destruct Mode as[(-> & ->)|(-> & -> &_& (owns&R) &_)].
- exact Parent.
- exact(RootKeep Quiet a(proj1 Ma)Site Path bs tx msg fence first owns R).
Qed.
Lemma YiFa input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(YiFZ ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2(or_introl(conj eq_refl eq_refl))).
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
Import QbRQ Qb5 QY QT Qpg QU Q8d QPi QcLt Qb0 Qcx QaJ QZ Qap QaF QaU Qsi Qk3 QQ QjI QbRP Qab Qbl Qao QJ Qac Qb9 Qk7 QaI Ql9 QN Qaq Qas QAs Qam QEs QbmJ QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiFb {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v:mapped y ->YF y ev ->YH ev ->YjS y bs pl rows n bo arr tx log builder msg fence first ev ->Ya y(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,y)=(Some(panSem.Return v),z) ->Yj z msg 32=Yj y msg 32.
Proof.
intros Mx Act Fr(a&b&RM& (fl&Rows) &Links)Key Run.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yx peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low&Span&Top).
assert(Away:Yaw(fun c len=>c=fence/\len=w2n first-w2n fence)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygyo y z ev hp a addr v fence(w2n first-w2n fence)Mx Act(conj(Ycg y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
Low Span Top(proj1(Yfk _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YiFc(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ s(n2w op)) ->YH ev ->Yaz s ev rec ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->forall site x args p ls rt,reached(YdM(Yi f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(Yi6f s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
subst f0.
pose proof(YgC6 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBk wcall wcx(YgV op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y87 _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5I op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5H op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y87 _ _ _ Here eq_refl))as(Px&Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YnU x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiFb(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2y(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Import QbK Qd3 QpP Qrs QcPN Qai QG Qaj QbS QcMC Qaa.
Definition YiFd {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->Yl e=Yl a ->forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->forall x p ls rt r z,reached(YdM(Yi f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z msg 32=Yj x msg 32.
Lemma YiFe input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFd a ev rec msg ->YiFY a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args(YQV f Wm Ne Nw)Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFc a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPO.
Module QcPP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QbRQ Qb5 QY QT Qpg QPi Qb0 QaJ Qap QbU QAU Qf1 Qaj QaU Qrs Qsi QQ QjI QbRP Qab Q0I QcME QcMD Qai Qao QJ Qac Qah QcP2 QcPG QcPO Qaa QaI QN QG QAs Qam QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Theorem YiFf(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ s(n2w op)) ->YH ev ->Yaz s ev rec ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YrM(YeC op)e P ->forall site x args p ls rt,reached(YeC op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgC6 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTM op Op)as(Cut&Only&Scan&_).
destruct(YgBk wcall wcx(YgV op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y87 _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrM(YKQ op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6r op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6t op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y87 _ _ _ Here eq_refl))as(Px&Kx).
destruct(Yi6w s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YnU x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiFb(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2y(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Definition YiFg {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YiER h op ev rec root 32 site f args.
Lemma YiFh input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFg a op ev rec msg ->YiFK a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))as Me.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor&Order&Ix&Handles).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFf a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPP.
Module QcPQ.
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
Import Q55 QEB QQ QJ QN Qae Qau.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh guestAst.
 
Lemma YiFi {F}(s t:state 64 F)ret q:mapped s ->evaluate(YiW,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Y8 z/\(exists hp,Yo z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q) ->memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y8 z/\(exists hp,Yo z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(Y13 s t ret P M Run _(fun x H=>proj1 H)_ Code))).
- intros x y G _ _ H;unfold P,Y8,YaK,Yo in*.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y(hp&stop& [H T Al[Lo Hi]_ _ _ _ Keep] &Keys&_)
((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) & (v&V&Fit) &Eq).
unfold Yo in H,V;rewrite H in Ptr,V;injection Ptr as<-;injection V as<-.
split.
+exists stop,fp,sp;split.
*unfold YaK;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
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
Import QbcR Qb5 QY QT Qpg QU Qkh QEB Qax Qb0 QaJ QZ Qap QAU QbK Qaj QgB QcLr QcMC QaU Qrs QcLG Q88 QpP Qsi QQ QbS Qab Qai QbF2 Qao QJ Qac Qah Qba6 QcPQ QcPO Qk7 Qaa QaI QN QG QAs Qam QEs QPe QiK Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QbU QjI Qbp Qx7 Qf1 QbcU Q0I QcPP QcP2.
Lemma YiFj mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\Yid op=f0/\mark=Yhd) \/
((op=241 \/op=242) /\YaA op=f0/\mark=Yb0)) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall site x args p ls rt r z,reached(before_mark mark(Yi f0))e site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(YaG(Yi3g op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3g op)outside_price(before_mark mark(Yi f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Ylq x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
Ya x(YgV op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(YgcF op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgcV op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi3U en z ex(proj1 Mx)Run). }
refine(YiFi en z rv(msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yh)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yh),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
pose proof(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(YgWa input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body)as(Keep&_).
pose proof(Yi5D input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnU x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.
Definition YiFk {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->Yl e=Yl a ->forall site args,YN site(strlit "ext_code_of")args ->forall x p ls rt r z,reached(YdM(Yi f0))e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yj z msg 32=Yj x msg 32.
Lemma YiFl input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFk a ev rec msg ->YiFd a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFj Yhd input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low(or_introl(conj Op2(conj Lf eq_refl)))Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
Definition YiFm {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->YN site f args ->YiER h op ev rec root 32 site f args.
Lemma YiFn input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFm a op ev rec msg ->YiFg a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFj Yb0 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low(or_intror(conj Op(conj eq_refl eq_refl)))Me En Fr Gap Ex Arena Layout Links W1 W2
site x args p ls rt r z At Here Invo Run Flow).
Qed.
End QcPR.
Module QcPS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb5 QT Qnm Q8d Qb0 QaJ Qap QAU QbK Qaj QcMC Qrs Qsi QQ Qab Qai QJ Qac Qah Qba6 QcPR Qk7 Qaa QaI QN QG Qam QEs QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QY QRH QaU QVk Q0I QcP2 Qf1 Qx7 Qxo QbU QjI Qao QpP.
Lemma YiFo input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(YgWZ input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiFp input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFk a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2
e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf);subst f0.
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(Ysb a u e x z Yhd _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFo input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(Y9S input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first
site(strlit "ext_code_of")args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
Definition YiFq {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->YiER h op ev rec root 32 site f args.
Lemma YiFr input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFq a op ev rec msg ->YiFm a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(Ysb a u e x z Yb0 _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFo input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(Y3f input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first
site(strlit "ext_code_of")args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
End QcPS.
Module QcPT.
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
Import Qjh Qc1K Qc7v QKS QHV QbhJ QT QU Qan QgB QbS Qxn Qai QJ Qgl QcOi QnS Qaa Qbh QaI QN Qaq QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiFs sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Yk6 s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YhQD sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time(proj1 Ix)Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>Yao u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t/\Yk6 s t bs tx msg fence first sel).
{ refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(fun u=>G u/\Yk6 s u bs tx msg fence first sel)D Visit(reached_root _ _)(conj(proj1 Ix)(Yon s s _ _ _ _ _ sel eq_refl))_ _ _ _ Run).
- intros u v E(R&A);split.
+exact(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+exact(Yim s u v _ _ _ _ _ sel A(Yon u v _ _ _ _ _ sel E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A)Fr;split.
+exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+refine(Yim s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(Ytw u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
apply Keep;unfold YB in Cell;lia.
- intros en last v At Fr Ad(R&A)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(YnK s en tx 8 20 key Fr TxKey)as Ty.
pose proof(YnK s en bs 72 20 key Fr BlockKey)as By.
split.
+exact(proj1(YgpF input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)).
+exact(Yim s en last _ _ _ _ _ sel A(YhaR sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)). }
exact(proj2 Pair).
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
Import QbYA Qee QbgQ QL9 Qd2 Qfa Qb0 QaJ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah QcOi QTG QUV Qaa QN QkC Q7L QG QkJ Qad QcPT Qaq QaR Qan QKS.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiFt input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->forall addr,YlY ev rec addr ->YeF ev rec addr ->cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,Yhz4 a root_msg/\addr=(root_msg+n2w 32)%w) \/
(w2n YG<=w2n bs/\exists owns ptr len,Y7 a bs tx msg fence first owns/\
owns ptr len/\w2n msg+176<=w2n ptr/\YB ptr len addr)) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcE a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(YVP YA a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yy _)E)LiveCell)as I.
destruct(YfP bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD YA a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y1Y stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Yi5V a h en ev(YRf a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFg ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfp a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeX en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YIW input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJy en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg&RootRecord&EqAddr)|(Sponge&owns&ptr&len&R&O&Big&Cell)]].
+exact(YNO en z ev rec addr _ Fr Gap Above Q Stack High).
+subst addr.
destruct(Yhz5 a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)as(Sponge&p&rs&count&b0&ar&lg&tag&f0&j&RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(Yhz6 a root_msg RootRecord).
pose proof(YFg ev bs p rs count b0 ar tx lg tag root_msg f0 j a en(conj A RootIx)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Actual).
destruct(YiDu input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j
D Hit U P Get ltac:(lia)Sponge target Query Arg Actual)as(_&Kept&_).
exact(YXw z ev rec _ _ LowWord Stack(eq_trans Kept(proj2(proj2 Q)))).
+pose proof(Yi5W a en bs tx msg fence first owns R Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
destruct(YiFs(fun _ _=>True)input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re)as(_&Keep).
destruct R as(hp&_&_&_&_&_&HeapTop&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len O)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YB in Cell;change(w2n Yz)with scratchStart in HeapTop;lia).
exact(YXw z ev rec addr _ LowWord Stack(eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End QcPU.
Module QcPV.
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
Import Qee QY Qb0 QaJ QZ Qap QgB Qbk Qai QJ QTG QcPU QVx QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiFu input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Yj u ev 112=Yj a ev 112/\forall root_msg,Yhz4 a root_msg ->Yj u root_msg 32=Yj a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(YiFt input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(Y6F a ev rec Fr Gap St)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(Yhz6 a root_msg RootRecord).
destruct(YUL a ev rec _ Fr Gap St LowWord)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End QcPV.
Module QcPW.
Import Qlp QcPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr Qdb Qgq QcW FrameIterationWork Qba QbV QaF Qbx Qa1 QaK Qai QaE QJ QN QG Qat QY QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
 
Lemma YiFv input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->YbP(dec_clock x)y j ->exists child rec parent prev rest,YaM x child rec((parent,prev)::rest) /\YF y parent/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
Yd1 x y parent prev/\Yj y parent 112=Yj x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEx input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd1 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaM x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QcPW.
Module QcPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhN Qd0 QY QT QaJ Qde QiD FrameIterationWork Qba QbZ Qak Qor QQ QtO Qeq Qaf Qao QJ QRE QTP QN SiteTracker QP1 Qju Qa8 Q5Y.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Lemma YiFw {F} (s t:state 64 F)p:allcalls(strlit "op_dispatch")p=[] ->lreach p s YA t ->False.
Proof.
intros Absent At.
pose proof(YfF _ _ _ _ _ _ At(conj eq_refl eq_refl:YN YA(strlit "op_dispatch")[Yaq]))as Here.
now rewrite Absent in Here.
Qed.
Local Lemma YiFx {F}(s t:state 64 F)g tail:lreach(If g YahJ tail)s YA t ->eval s g=Some(ValWord(n2w 0)) /\lreach tail s YA t.
Proof.
intro At;destruct(YdOR _ _ _ _ _ _ At)as[(Impossible&_)|(w&Guard&Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(YiFw s t YahJ eq_refl Branch).
Qed.
Local Lemma YiFy {F}(s t:state 64 F):lreach YA s YA t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&u&Edge&Rest)];[reflexivity|].
unfold YA in Edge;inversion Edge;subst.
exfalso;exact(YiFw _ _ Yv0 eq_refl Rest).
Qed.
Theorem YiFz {F}(s caller:state 64 F):lreach YU s YA caller ->memory caller=memory s/\globals caller=globals s/\
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygh s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq YfX Ybu))s YA caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible&_)|(value&V&Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as<-.
set(ready:=Ya0 s)in*.
change(lreach(Seq YfX Ybu)ready YA caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible&_)|[Selection|(next&_&Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(YiFw next caller Ybu ltac:(vm_compute;reflexivity)Finish). }
destruct(YiFx ready caller _ _ Selection)as(Done&RunGuard).
destruct(YiFx ready caller _ _ RunGuard)as(Running&PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible&_)|(pc&_&Test)];[discriminate Impossible|].
destruct(YiFx _ _ _ _ Test)as(_&ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible&_)|(err&_&Call)];[discriminate Impossible|].
pose proof(YiFy _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(Ygh ready ev rec=1);unfold Ygh.
rewrite(YayT ready false _ rec 32 Cur Done),(YayT ready true _ ev 104 Ev Running);reflexivity.
Qed.
Lemma YiG0 {F}(s:state 64 F)n:YeP s n ->n<=Yayu ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygh s ev rec=1) ->exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 64=panSem.Word gas/\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(YayG s n Potential)as(ev&rec&tail&Ev&Cur&_&Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=YG0 s(ev,rec)+Ygt s tail)in Rank.
unfold YG0 in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(Yj s ev 64)as[gas]eqn:Gas.
unfold Ybj in Rank;rewrite Gas in Rank;unfold Yayu in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End QcPX.
Module QcPY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QfL Qdb QcPX Qe7 Qcx QaJ QcW FrameIterationWork Qba QbZ Qak QaF Qbx Qa1 QaK QaE QJ Qac Qkq Qsu QZL QTP QN Qat Qa8 Qlr Q5Y.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition Y8d {F}(x:state 64 F):=
(exists n,YeP x n/\n<=Yayu) /\
(forall ev,YF x ev ->Ydw x ev).
Lemma YiG1 {F}(x a:state 64 F):Y8d x ->Yl a=Yl x ->
(forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ygh x ev rec=1) ->Yd9 a/\(forall ev,YF a ev ->YKC(memory a)ev=true) /\
forall op,~YgCr a op.
Proof.
intros((n&P&Bound) &Al)Frame Ready.
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
destruct(YiG0 x n P Bound Ready)as(ev&g&Ev&Gas&Cap).
rewrite Ybp in Gas;injection Gas as<-.
destruct(Al ev Ev)as(len&Len&Multiple).
rewrite Ybp in Len;injection Len as<-.
assert(Unique:forall e,YF a e ->e=ev).
{ intros e A;unfold YF in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold Yyk;apply andb_true_iff;split.
+now apply N.eqb_eq.
+now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(Ye4Z x ev(Al ev Ev)Cap).
- intros op(e&A&Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.
Lemma YiG2 {F}(x y:state 64 F)j:evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->
~YbP(dec_clock x)y j ->Y8d x ->Yd9 x/\forall op,~YgCr x op.
Proof.
intros Run W NC Meter.
destruct(YEE _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiG1 x x Meter eq_refl Ready)as(C&_&Safe).
exact(conj C Safe).
Qed.
Definition YiG3 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
~YbP(dec_clock x)y j ->forall pc(op:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w op)) ->reached driver head YA(Ybk(Ya0(dec_clock x))pc) ->
(List.In(w2n op)YgCp \/w2n op=60 \/List.In(w2n op)Ym5) ->Y8d x.
Lemma YiG4 {F}(start head:state 64 F)cut bs tx msg fence first Live:YiG3 start head cut bs tx msg fence first Live ->Yi0r start head cut bs tx msg fence first Live ->Yi0o start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbP(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
destruct Writer as[In|(Range&Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(YiG2 x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site(or_introl Range)))(w2n b)Failure).
Qed.
End QcPY.
Module QcPZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdh QaA QbA QbUw QbUx QbP Qar Qd8 Qjs QY Qdz QdW QZ Qd6 QQ QoF QcN Qn0 Qbh QaI QN Qaq Qas Qaxm Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YiG5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YbO bs tx log bo arr floor ->
(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YOY bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M((hp&old&fresh&warm&L) &Cat)Sub(Before&After&Arr&End&Low)Keys Dom Byte W.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,YOY bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:Yc1 s hp(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y(Sub b len B)Seg). }
assert(Lay:Ygq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(YgLY s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(YgLW s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al(conj(N.le_refl _)Max)ltac:(apply Keys;cbn;tauto)ltac:(apply Keys;cbn;tauto)Dom Byte Keep)as(_&_&_&_&_&_&_&_&BG1&TG1&Block1&Tx1&Warm1&_).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj(YkI s t hp hp _ _ Gr(N.le_refl _)Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h&parts&records&zones&os&fs&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway).
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybd s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:YcM t hp dir parts records zones).
{ refine(Yps s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)ltac:(apply Keys;cbn;tauto)_).
intros b len Piece a C.
pose proof(Ynk _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yu2 s hp dir _ _ _ floor Lists Floor b len Piece).
unfold YB in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
split;[exact(YkI s t hp hp _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeOE s t hp hp r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Keep;[right|];assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(YeOE s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(Yde s hp index b len Ready Seg).
unfold YB in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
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
Import QaA QTY QbUw Qar Qdz QaJ QQ Qab Qcr QJ QcPZ Qwh QcN QN QG Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Theorem YiG6 start a b:mapped start ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 64)) ->evaluate(YA,a)=(None,b) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbO bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo((Reg&Links) &ev&rec&Fr&Small&Gap&Stack).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLV start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[split|exists ev,rec;auto].
- exact(YiG5 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(path_mapped _ _ _ _ M Site)Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(Yf3c a b bs tx msg fence first hp hp owns hp 0(w2n bs+72)
(proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte(N.le_refl _) (or_intror _)_ Links).
+unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Sub;left;left;right;right;right;right;right;auto.
+intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End QcPa.
Module QcPb.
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
Import QbV1 QiE QaJ QQ Qab Qcr QJ Qwh QoF Qb4C QcN QN QhQ QG Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Lemma YiG7 a b:mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall k,List.In k YiF ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->memaddrs b=memaddrs a ->be b=be a ->
(forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split.
- refine(Yet8 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(YMZ a b bs tx msg fence first hp hp owns hp 0(w2n pl)
(proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte Low(or_intror Prefix)_ Links).
+unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros x Lw Hi _;apply W;lia.
Qed.
End Driver.
Theorem YiG8 input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)a b op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->Ykn op ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->YhA start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->let L:=fun s=>(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s) /\Ycl s in
L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L(Reg&Stack).
destruct(YgLf input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St&Keys&_&_&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(conj(YiG7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b(path_mapped _ _ _ _ M Site)Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End QcPb.
Module QcPc.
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
Import QoF QaA QgJ QbA QgK QbP Qar Qd8 Qag Qb4A Qdz QdW QaJ Qa7 QayX QCC Qd6 QQ Qab Qcr QJ Qwh QcN Qayc QqS QRu Qbh QaI QN Qaq QG Qaz Qbv Qfj Qae QbDb Qcu.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Theorem YiG9 input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->Ycl s ->Ycl t/\
(forall key,List.In key YiF ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->let Live:=fun u=>(Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u) /\Ycl u in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Live((Reg&Links) &Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YGt s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlR;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(YMZ s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Yc1 s hp owns items ->forall a,Yh8 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet6 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YV in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(Ycw s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(Yzp s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yet0 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Ynk _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yu2 s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YB in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Yde s hp ix b len Ready Seg).
unfold YB in C;apply W;lia.
Qed.
Theorem YiGA input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->let Live:=fun u=>(Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u) /\Ycl u in
Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(YiG9 input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes
D M0 Site _ Call Sub End Geo State).
intros hp H Max(ev&rec&Fr&Small&Gap&Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G&_) &_) &_).
destruct G as(h&old&fresh&warm&L).
change(YGt s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr&_&HeapMax&BL&TL&MF&Fst&Limit&Bs&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Geo as(_&_&_&TxEnd&Low).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlR;lia).
destruct(YKh input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold YS5;lia|lia].
Qed.
End QcPc.
Module Q2H.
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
Import QaA QkL QiE Qar Q2P Qdz QaJ QQ Qcr QJ QcPa QcPb QcPc QcN QN QhQ QG Qaz Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P:= ((Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes/\Yax s) /\Ycl s).
 
Lemma YiGB(s t:state 64 F):Live s owns ->
(forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Live s wide ->Live t wide) ->YeT s t bs tx msg fence first.
Proof.
intros(((Tables&Packet) &Links) &Stack)Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(YqH s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide(fun _ _ I=>or_introl I)
(conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.
Theorem YiGC input ctxt s0 k a b(op:word 8)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->
(Ykn op \/w2n op=64 \/w2n op=92) ->YhA start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax a) /\
Ycl a ->YeT a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(YiGB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(YiG8 input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op
D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto)Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiG6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(YiGA input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes
D M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))End Geo Init).
Qed.
End Q2H.
Module Q3P.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qgf QY QT QU Qe5 QBF QaJ Qap QbSS QaU QQ QI8 Qbk QaE Qce QJ Qac Qah Qms QoF QcN QiL Qil QN Qacl QbEv Qat QEL Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Variables ev rec:word 64.
Let observe:=fun s=>G s/\Ya5 s ev rec.
Lemma YiGD s t:Yl t=Yl s ->observe s ->observe t.
Proof.
intros Frame((R&Links) &St);split;[split|].
- exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(Ycc s t Frame Links).
- exact(Yh7 s t ev rec(f_equal(@Yy F)Frame)St).
Qed.
Local Abbreviation keep:=(Yi0T bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem YiGE s t op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->observe z) ->evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply YiGD with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz)).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YtI entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YiGD with(s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R)Su).
Qed.
Theorem YiGF s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->eval s Yaq=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target ->
(forall x u v,reached YA s(Yi guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yi guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(YiN YA s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaZ s(n2w 71))in*.
eapply YiGE;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YahP as(cost&Route).
pose proof(YdAL YA s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye3t en fin(n2w 71)YgFu(Yi guestFn_op_selfbalance)r observe(YiGD)
(ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgFu(@nil(panSem.v 64))=Some(Yi guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached YA s(Yi guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(Yfb5 _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St);exact(proj1 St).
- intros x y E;now apply YiGD.
- intros stmt x y o0 fuel Check Mx(R&St)Run0 Flow0.
destruct(Ytj stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1&Keys&Low0).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr0&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom&_&Byte&_).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low0 p(N.le_trans _ _ _ B Max))R)St1).
- eapply YiGD with(s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Q3P.
Module QcPd.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaJ QaU Qbn QQ Qbk QaE Qcr Qce QJ QaV Qac Q3P QcN Qil QN Qacl Qat Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YiGG(s:state 64 F)(byte:word 8)lower:=let entry:=YaZ s(w2w byte)in
forall steps dest fn args ret,YfU(w2w byte)dispatcher=Some(steps,Some(Seq(panLang.Call dest fn args)(panLang.Return ret))) ->reached YA s(panLang.Call dest fn args)entry ->forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->YaX res ->lower<=clock z ->L entry ->L z.
Lemma YiGH s t:Yl t=Yl s ->L s ->L t.
Proof.
intros Same(Reg&ev&rec&Fr&Small&Gap&Stack).
destruct(YiGD bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto].
Qed.
Lemma YiGI s(byte:word 8)lower cost p r z:let en:=YaZ s(w2w byte)in
YiGG s byte lower ->YfU(w2w byte)dispatcher=Some(cost,Some p) ->YaEX p=true ->reached YA s p en ->evaluate(p,en)=(r,z) ->Yaf r ->lower<=clock z ->L en ->L z.
Proof.
intros en Leaf R Check Here Exec Flow Cut Start.
destruct p;try discriminate Check.
- destruct p1;try discriminate Check;destruct p2;try discriminate Check.
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec;rewrite fix_clock_evaluate in Exec.
lazymatch type of Exec with context[evaluate(?q,en)]=>set(call:=q)in*end.
assert(At:reached YA s call en)by(eapply reached_child;[exact Here|constructor]).
destruct(evaluate(call,en))as[[x|]u]eqn:E in Exec.
+injection Exec as<- <-;exact(Leaf _ _ _ _ _ R At _ _ E Flow Cut Start).
+assert(T:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
apply(YiGH u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _)in Exec;[destruct(_<=?_)in Exec|];injection Exec as _<-;reflexivity.
- apply(YiGH en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _<-;reflexivity.
Qed.
Theorem YiGJ s t(byte:word 8)lower:eval s Yaq=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YiGG s byte lower ->evaluate(YA,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time(Reg&ev&rec&Fr&Small&Gap&Stack).
set(en:=YaZ s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))YzK)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEY in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(YfU(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(YkY _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
pose proof(YiN YA s s t _(proj1 M) (reached_root _ _)Fetch Call)as At.
assert(Here:reached YA s p en)by exact(YdAL _ _ en(w2w byte)eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:Yaf r).
{ destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(w2w byte)k(proj1 M)Fetch Call W)as(y&j&J& [(rv&Ret&_)|(exn&h&Throw&_)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as ->_;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as ->_;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(YaO _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(YiGD bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(YiGI s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz&next&cursor&Record&Low&Fits&Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->Yaf o ->G y/\Ya5 y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as<- <-;exact(conj Gz Sz). }
destruct(YiGE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t(w2w byte)Fetch M Record Low Fits Own Room Transfer Call)as(End&S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End QcPd.
Module Qlc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL QiM QfL QiE Qdb QY QaJ QcW FrameIterationWork Qba QbZ Qak QaF QoG Qbx Qa1 QQ QaK Qje Qab QaE Qcr QJ Qah Qms Qkq QON Qsu Q2H QcPd QeX QkN QcN QN Qat Qa8 Qcu.
Import Qre QeZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Definition YiGK {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j ->YiEz x ->YeT x y bs tx msg fence first) /\
(~YbP(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybk(Ya0(dec_clock x))pc in
~YeK a b ->List.In(w2n b)Yfr ->~Ymy a(w2n b) ->reached driver head YA a ->forall u,evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->
(~YNZ a(w2n b) ->YbS start y ->
(YiF8 a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiF5 a u bs tx msg fence first) /\
(~List.In(w2n b)Yn2 ->Ynz bs tx msg fence first y))).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
 
Definition Y8c(a:state 64 F) (op:word 8)lower:=forall wide:word 64->N->Prop,(wide=owns \/YNZ a(w2n op) \/List.In(w2n op)Yn2) ->
(forall p len,owns p len ->wide p len) ->YiGG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.
Definition YzM(s:state 64 F)lower:=forall a u(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->w2n op=71 ->Ym2 owns a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->L a ->YeT a u bs tx msg fence first.
 
Definition YiGL(s:state 64 F)lower:=forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->~YeK a op ->List.In(w2n op)Yfr ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->
(YNZ a(w2n op) \/List.In(w2n op)Yn2) ->YeT a b bs tx msg fence first.
Lemma YiGM(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->Ym2 owns s ->YzM s lower ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->List.In(w2n op)Yfr ->Y8c a op lower) ->YiGL s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71/\Ym2 owns a))as[(Byte&Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(Yxv _ Writer)as(_&_&Ar&_).
assert(Info:~Ykn op/\w2n op<>64/\w2n op<>74).
{ unfold Ykn;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr&Hash&Ne).
assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:Yy a<>Yy s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
pose proof Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybj,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash(or_introl Writer)Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(YiGB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(YiGJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch(path_mapped _ _ _ _ M At) (Incl packet bytes Owned)Room(Leaf wide(or_intror Light)Incl)E Time Init).
Qed.
Lemma YiGN(start s:state 64 F)lower(I:state 64 F->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,YF s ev ->Ybj s ev 16=0) ->Ym2 owns s ->YzM s lower ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->YHL(w2n op) ->~(w2n op=71/\Ym2 owns a) ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)) ->Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a(lower+1) ->L a ->List.In(w2n op)Yfr ->Y8c a op lower) ->YiGK start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x) ->YiF9 start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&Other).
destruct Lx as(Lx&_).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(YiGH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl(proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:YdE L s a(lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(YiGM s lower M Owned Room EmptyHead TargetHead Balance Dispatch
a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.
Lemma Ylz {F}(Live:state 64 F->Prop)s a lower:YdE Live s a(lower+1) ->YdE Live s a lower.
Proof.
intros(x&Past&On&Time&Eq&Hist).
exists x;exact(conj Past(conj On(conj(N.le_trans _ _ _(N.le_add_r _ _)Time)(conj Eq Hist)))).
Qed.
End Qlc.
Module QcPe.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qhe QY Qa9 Qn0 QaI QVK QaR QN Qas QaQ Qae.
Open Scope N_scope.
 
Lemma YiGO {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:Y7 s bs tx msg fence first owns ->Ycb s other_bs other_tx msg f lo key ->Ycb s bs tx msg fence first key.
Proof.
intros(hp&_&_&_&P&_&_&_&Lower&Middle&Upper&End&B&T&_)
(Al&Floor&X& (h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&Rest) &Held).
rewrite B in Bs;injection Bs as<-.
rewrite T in Ts;injection Ts as<-.
unfold Yo in H,P;rewrite H in P;injection P as<-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End QcPe.
Module QcPf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QkL QiM QfL Qdb QaJ QcW FrameIterationWork Qba QbZ Qak Qbx Qa1 QaK Qje QaE Qcr QJ Qkq QcPY QON Qre Qlc QeX QN Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import QcNY QcPe QcNX QaR QbV QcZ QY Qac Qb6 QaF.
Definition YiGP {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->
(YbP(dec_clock x)y j ->YiEz x ->YeT x y bs tx msg fence first) /\
(~YbP(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->let a:=Ybk(Ya0(dec_clock x))pc in
~YeK a b ->List.In(w2n b)Yfr ->~Ymy a(w2n b) ->reached driver head YA a ->forall u,evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->YbS start y ->
(w2n b=240 \/w2n b=245) ->YiF8 a u(w2n b) ->YiAo a u msg).
Lemma YiGQ {F}(a:state 64 F)v:List.In v Yfr ->~YNZ a v ->~List.In v Yn2 ->
(v=60 \/List.In v Ym5) /\~Yd9 a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v Ym5).
{ unfold YNZ in Heavy;unfold Yfr in In;unfold Yn2 in Outside.
unfold Ym5;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold YNZ;tauto].
Qed.
Lemma YiGR {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):
(forall y,Live y ->exists owns,Y7 y bs tx msg fence first owns) ->YiG3 start head cut bs tx msg fence first Live ->YiGP start head cut bs tx msg fence first Live ->YiGK start head cut bs tx msg fence first Live.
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
exact(YiGO u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(YiGQ a _ Writer Heavy Outside)as(Range&Fail).
exfalso;apply Fail;exact(proj1(YiG2 x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QcPf.
Module Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeZ BBCopy QfL QY Qaqd QcPX QaJ FrameIterationWork Qba QbZ QaF QaX Qbx Qa1 QaK QJ Qac Qiu QcPY Qsu QN SiteTracker QG Qa8 Qlr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YiGS {F}(s t:state 64 F):follows_route dispatch_edges YU s YA t ->lreach YU s YA t.
Proof.
intros R.
assert(L:lreach YU s YU s)by constructor.
do 7(let q:=fresh "q" in let u:=fresh "u" in
destruct R as(q&u&D&Edge&R);injection D as<-;destruct(YdOP _ _ _ _ Edge)as[Step|(f&args&ls&rt&Bad&_)];
[pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_& ->);exact L.
Qed.
Lemma YGv {F}(start a x:state 64 F):code start=Yh ->reached QG.entry_call start YA a ->Yl a=Yl x ->Y8d x ->Yd9 a/\forall ev,YF a ev ->YKC(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(YeG _ _ _ _ start a dispatch_iteration_route Code Site)as(iter&_&Route).
destruct(YiFz iter a(YiGS _ _ Route))as(Mem&Gl&Flag).
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ygh x ev rec=1).
{ unfold Ygh,Ybj,Yj;rewrite<-M,<-G,Mem,Gl;exact Flag. }
destruct(YiG1 x a Meter Frame Run)as(C&S&_).
exact(conj C S).
Qed.
Definition Yj5 {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->live_history Live head x ->forall a(op:word 8),Yl a=Yl x ->reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
(List.In(w2n op)YgCp \/w2n op=60 \/List.In(w2n op)Ym5) ->Y8d x.
Lemma YiGT {F}(start head:state 64 F)lower bs tx msg fence first Live:Yj5 head lower Live ->YiG3 start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (Ybk(Ya0(dec_clock x))pc)op eq_refl Site Fetch Range).
Qed.
End Qov.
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
Import BBCall QbRS BBCopy QtP Qdb QcOV QbRM Qb0 QaJ QcW FrameIterationWork Qba QbZ Qak QbV QbK Qta Qbx Qa1 QaK QbO Qje Qai QaE QcNN QJ QcOb QN QAa QG Qat Qau.
Import QcNY.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiGU(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBm a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBq a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaM x ev rec tail ->Yaz a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall z,YiAK a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiDP a u ev rec ->YiDa a u ev rec ->YUX start a a u ev rec tail lower/\YiAq a u.
Theorem YiGV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YiGU start lower ->YiDQ start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(YiDc input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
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
Import BBCall QbRS BBCopy QtP Qc0S Qbvn Qdb QcPg QcOV QcOf QbRM Qb0 QaJ QcW FrameIterationWork Qba QbZ Qak QbV QbK Qaj QjX Qbx Qa1 QQ QaK QbO Qje Qab Qai QaE QcNN QAn QJ Qzh QcOc QcOb QN QAa QG Qat Qau.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Theorem YiGW input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YiGU start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(YiDf a u ev rec Ma Fr Gap Open)as Resume.
destruct(YiDi false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)as(_&_&Capture&Obs& (caller&V&Q&Fits&Fields) &Address&child&cr&msg&Act&C&Fc&G&L&Link&B).
split;[|exact Address].
refine(conj Obs(conj(YhGs caller u ev rec tail root stack Nest(proj1(proj1 Q))Fits(fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End QcPh.
Module QcPi.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK QcNv QcNx QcNz QcLY QcO0 Qsi QcNZ.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import Qey BBCall QbRS Qfr BBCopy QtP QkF Qb2 Qdb Qvp Qjd QbRM QuH QaJ QcW FrameIterationWork Qba QbZ Qak Qet QcJv Qbx Qch Qa1 QaK Qje Qjv Qai QaE Qjj Qej Qer QdF Qv5 Qia Qct Qwm QwX QAa QG Qat QvN QmX Qu9 Qt3 Qh9 QcNq QlA QCj QtY Qau.
Import Qab QQ Qaj QN QJ QcNr QcL4 QbNt Qac Qb0 Qap Qi4 QjB QcNs QcK1 QeZ QbK Quj Qta QbV QbO QjX Qav Qqm Qzh QcNS QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiGX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi6b start lower ->Ymg start lower ->YiBq start lower ->YiBp start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold Yn2 in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w(w2n op))) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6e input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBa input ctxt s0 k lower a u e e ev rec Yhd(Yi f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w(w2n op))) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiBy input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiC0 _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(YiBw start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)as[Ok|(z& (en&mid&Reach&ReturnG&Quiet&Origin&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiAt(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_introl Quiet)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(intuition congruence)Ex(fun _=>conj Quiet(conj Origin Operand))ltac:(intro Contra;contradiction)).
Qed.
End QcPi.
Module QcPj.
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
Import Qjt QbYS QbXd QbXg QbYP Qbur Qbut Qbuu Qbra QDc Qbuz Qbux QbZ3 QbXR QbYO QbkR Qbv2 Qbv3 QbXf Qtv QbhV QbhX Qee QCu QHf Qbha QiA Qcs QY QT Qa2 Qkd Qan QaJ QZ QfQ QaF QbK Qaj Qco QaU Qqv QaN QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qby Qkk Qaa QN Qaq QdC SiteTracker QG.
Import SourceSemantics Parameters.
Import QcLA Qwo QbEN QjX Qj2 Qaj QG QjB QbhY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Theorem YiGY input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yu3 s ev rec ->Yad s ev ->Yj t ev 112=Yj s ev 112.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k s D Site)as(block&Hb&Floor).
rewrite Bs in Hb;injection Hb as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(Ygph input ctxt s0 k YA s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root YA s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YJN input ctxt s0 k YA s h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgV7 input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3E input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log(fun h' mid H E Path=>Y0g input ctxt s0 k YA s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2&_&_&_&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(YgU7 s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QcPj.
Module QcPk.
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
Import Qh8 Qjt QaF Q1P QdV Qfq Qku Qb0 QUU QaJ Qap QbK Qaj Qwo QbEN QRe QMD QjX QcNa QQ QbS Qbk Qab Qai QJ Qaa QN QZm QGf QG QUV QVx Qfa QY Qac.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiGZ input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->(op=49 \/op=63 \/op=59) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YRM a ev rec ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YA5)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(Y6F a ev rec Fr Gap St)as(_&Hand&_).
pose proof(YcE a ev rec St)as Floor0.
refine(YVP YA a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:YnE h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YSq h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t ev 112=Yj h ev 112).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(YiBG input ctxt s0 k _ YCF h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- exact(YiBG input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiBJ input ctxt s0 k _ YBz size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
destruct(Y6F t ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite<-Slot.
Qed.
End QcPk.
Module Que.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QbRW Qi8 BBCopy Qdb Qte QuH QcKM Qj2 Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QaM QcM QRe QcNl QjB QcL4 QcNb QcKL QcK1 QcJv Qbx Qa1 QQ QaK Qje Qab Qai QaE QJ QeX QN Q7L QAa QG Qat Qqu QpF Qh9 Qau.
Import QeZ QcPj QUV QcPV QcPk QY QjX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiGa input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YqA start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->YNZ a(w2n op) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y8 a ->qbb a ev rec u/\
(~List.In(w2n op)Ym5 ->Yj u ev 112=Yj a ev 112).
Proof.
intros D start U P Warm(Self&Log&Destr&Transient&Storage&Writes&Core)head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u/\Yj u ev 112=Yj a ev 112) ->qbb a ev rec u/\(~List.In(w2n b)Ym5 ->Yj u ev 112=Yj a ev 112))by(intros(Q&Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E&Buf)|(I&Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(YiFu input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(YiB1 input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(Yi3I input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(YiGY input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YhzJ input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap(Yi2G input ctxt s0 k a ev rec D Site Tab)). }
exact(Yhz1 input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap(Yi2G input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(Yi10 input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(Yi0z input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&aa&ak&Linked&_).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yi0x input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak
D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof Ex as((Act2&_) &_).
unfold YF in Act,Act2;rewrite Act2 in Act;injection Act as<-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yhzf input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap(Yhzn input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(YiBN _ _ _ Warm(YiBO _ _ _ Core)Acc
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(YiGZ input ctxt s0 k lower a u ev rec(w2n b)D U P Site
ltac:(tauto)Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiBI input ctxt s0 k lower a u ev rec(w2n b)D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBP[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl))head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YiGZ input ctxt s0 k lower a u ev rec 59 D U P Site(or_intror(or_intror eq_refl))Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiBK input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBP[60;59]_ _ 60 Warm Core(or_introl eq_refl)head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YiBk input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(Yi2v _ a u ev rec l(w2n b)M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Ex Logs Pb Arena Buf Body).
Qed.
Lemma YiGb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YqA start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->YNZ a(w2n op) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y8 a ->YdA a u ev rec/\Yad u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(YiGa input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End Que.
Module QtR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QkQ Qi8 BBCopy QqY QcPh QcPg QcOV Qav Qb0 QaJ FrameIterationWork Qba Q4N QbZ Qaj QcM QQ QaK QbO Qje QjN QcO8 Qai Qcw QcPi Qaf Qao QJ Qkq QcKD QON QeX Que Qaa QN QjE QG QpF Qh9 Quj Qve QtY Qau.
Import Qre QbV QjX Qta.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma YiGc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YSc[60;59]start lower ->YA4 start lower ->YzY start lower ->YiBp start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YiBM _ _(YiBO _ _ _ Core))as Calls.
exact(YiGX input ctxt s0 k lower D U P(Yi6o _ _(Yi8A _ _ Calls))Head(YiCM input ctxt s0 k lower D U P Calls Head(YiFG _ _ Paid)
(YiFH _ _ M Paid)
(YiDS input ctxt s0 k lower D U P Head Cr(YiGV input ctxt s0 k lower D U P(YiGW input ctxt s0 k lower D U P))))).
Qed.
Import QeZ QcW Qbx QAa Qa1 Qat QaE Qje Qak QbK Qap Qdb.
Definition payment_rejected(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->Y8(dec_clock x) ->List.In(w2n op)Yn2 ->~YiF8 a u(w2n op) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Lemma YiGd input ctxt s0 k head lower bs tx msg fence first Live:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Ymg start lower ->YqA start lower ->YiBp start lower ->YgBQ start lower/\payment_rejected start lower ->YiF9 start head lower bs tx msg fence first Live ->YiF2 start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch(Dispatch&Reject)Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop&Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass&Other).
pose proof(YBr(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[I _];contradiction).
pose proof(Yn _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Arena:Y8 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl(Yn _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y9V(w2n fp)(globals(Ybk(Ya0(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybk(Ya0(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6W start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6d _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(YNZ a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New&Outside).
destruct(classic(List.In(w2n b)Yn2))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:QjX.qbb a ev rec u \/Qta.YUX start a a u ev rec tail lower/\
YiF4 a u bs tx msg fence first).
{ destruct(classic(YiF8 a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(Yep x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yd9(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YNZ;do 7 right;left;exact(conj(eq_sym Q)C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yep x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_&_&Tag&_).
destruct(proj1(Kind fresh(proj1(proj2 Cu)))Tag)as(Create&Address).
exact(YiF6 a u bs tx msg fence first Address(New Create)parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(Yi0V u(YjN(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(YiF7 start a u lower bs tx msg fence first ev rec tail root stack(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest Step Pass(Yi0V x a bs tx msg fence first eq_refl Keys)). }
pose proof(YiGb input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out&Obs) &_).
pose proof(proj1 Out)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0V u(YjN(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yi0O bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest Et Ct Obs Pass(Yi0V x a bs tx msg fence first eq_refl Keys)).
Qed.
End QtR.
Module Qmq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QY QbV Qkq Qm5 Qhe Qa8 QcZ.
Open Scope N_scope.
Definition Yk0 {F} bs tx msg fence first(s:state 64 F)ev:=exists pm addr,Yj s ev 112=panSem.Word pm/\Yj s pm 32=panSem.Word addr/\
(YcL bs addr \/Ycb s bs tx msg fence first addr) /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
 
Definition YsX {F}(s:state 64 F)ev rec tail:=
(Yj s rec 16=panSem.Word(n2w 2) /\Yj s ev 112=Yj s rec 40) \/exists(p:word 64)r m pm,List.In(p,r)tail/\Yj s r 16=panSem.Word(n2w 2) /\
Yj s r 40=panSem.Word m/\Yj s ev 112=panSem.Word pm/\
w2n ev+280<=w2n(pm+n2w 32)%w/\Yj s pm 32=Yj s m 32.
Lemma Yt5 {F}(s:state 64 F)bs tx msg fence first ev rec tail:YaM s ev rec tail ->Ynz bs tx msg fence first s ->YsX s ev rec tail ->Yk0 bs tx msg fence first s ev.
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
End Qmq.
Module QcPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qe5 Qb0 Qt2 QNR QCx QxX QaJ QZ Qap QaU QtV Qbn QQ Qbk QaE Qah QVx Qkx QN Qat QkJ QOX QHF Qgx.
Open Scope N_scope.
Import Parameters.
Local Opaque Yh guestAst evaluate dispatcher.
Import SourceSemantics.
Definition slot_state {F}(origin x:state 64 F)ev rec:=Yaz x ev rec/\Yj x ev 112=Yj origin ev 112.
Lemma YiGe {F}(origin x y:state 64 F)ev rec:Yy y=Yy x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(Yep x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YiGf {F}(s t:state 64 F)ev rec op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YA,s)=(None,t) ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->slot_state s z ev rec) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(Y6F s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yj;fold a.
set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma YiGg {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yaz s ev rec ->evaluate(Yi guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yaz t ev rec/\Yj t ev 112=Yj s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(Ye2i s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev&R&Empty&Placed) &Bank&Record).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye2e s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem YiGh {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yaz t ev rec/\Yj t ev 112=Yj s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yaz x ev rec/\Yj x ev 112=Yj s ev 112).
refine(Ye2h ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(Yep x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(YZo stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(Y6F x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(YfAr stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Good)Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(YiGg x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.
Lemma YiGi {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->slot_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yi guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YiGe origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(YiGg en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans K W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yi guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YiGj {F} exchange(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w(YKO exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YA,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaZ s(n2w(YKO exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(Ye3x exchange)as(Route&Look).
apply(YyT en z _ _ _(fun x=>slot_state s x ev rec)r Route Look eq_refl M(fun x y=>YiGe s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange;
[refine(Ye3c ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye3b ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:slot_state s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>YiGe s x y ev rec)
|exact(fun x y a b i j sp r=>YiGi s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split;
[exact(YZo stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(Y6F x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(YfAr stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Fw)W)). }
exact(YiGf s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.
Theorem YiGk {F}(s t:state 64 F)ev rec b:144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YA,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(YiGf s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGh b(YaZ s(n2w b))z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End QcPl.
Module QcPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT Qag QU Q1b Q0M Qfa Qb0 Qt2 QaJ QZ Qap QI2 QI0 QlM QGX QIA QYr QaU QaZ Qbn QQ Qbb Qbk QKl Qah QVx QcPl QN QkJ Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YiGl {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Yaz s ev rec ->evaluate(YPM,s)=(r,t) ->Yaf r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCT s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCV s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCU x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCW x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yaz u ev rec).
{ apply(Ye1W s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yz)with scratchStart in Fit;lia]. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
destruct(Y6F u ev rec Fr Gap Lu)as(Cls&_&_&Apart&_).
pose proof(YfAr YQZ u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(Ye1X s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold Yj;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n Yz)with scratchStart in Fit.
destruct Fr as(_&HiEv&_);change(w2n ev+280<=2965299200)in HiEv.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiGm {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Yaz s ev rec ->evaluate(Yi guestFn_op_push,s)=(r,t) ->Yaf r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVC s nbytes Arg)in Run.
destruct(Y6F s ev rec Fr Gap(conj Stack(conj Bank Packet)))as(Cls&_&_&Apart&_).
change(evaluate(Seq(push_charge nbytes)YPM,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(YZo(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+exact(YfAr _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Good).
- pose proof(YZo(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YfAr _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhL s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yar _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YiGl u t ev rec hp nbytes r(YQ _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem YiGn {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Yaz s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbtK b Range)as L.
unfold routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yi guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtN b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtg b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(YiGm en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(Yep u t ev rec End Next)|unfold Yj;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.
Theorem YiGo {F}(s t:state 64 F)ev rec hp b:95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Yaz s ev rec ->evaluate(YA,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(YiGf s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGn b(YaZ s(n2w b))z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QcPm.
Module QcPn.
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
Import QJ9 QO6 QY Qd2 Qj2 Qes QaJ QZ QaF QSD QtV Qgv QQ QbO Qbk Qzq Qcr QJ QN QG QkJ Qtm.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qb0 Qt2 Qap FrameIterationWork QaE Qat Qe5 Qgx Qac QbZ QeF Qei QaU.
Import QVx QcPm QcPl QLP Qad QbaJ Q8I Qfa QiR.
Local Opaque YwC YcH.
Theorem YiGp input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8)hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YeK a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->Yaz a ev rec ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(YA,a)=(None,out) ->YdA a out ev rec/\Yj out ev 112=Yj a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcE a ev rec Sx)as Low.
assert(B:Yp9(w2n op)=true ->YdA a out ev rec)by(intro Test;exact(Ye41 a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(Yhz2 a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(YiGo a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(YiGk a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(Yhz3 input ctxt s0 k a out root stack ev rec tail op D Site(or_introl LoadOp)Fetch M N Sx Call).
- exact(Yhz3 input ctxt s0 k a out root stack ev rec tail op D Site(or_intror Jump)Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(YiGj ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(YgWt a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other&Active&Test)].
+exact(YfgF a out ev rec op E Fetch M Fe Gap Sx Call).
+unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg4A a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QcPn.
Module QcPo.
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
Import Qb3 QdB Qaq Qhe QaR QVK Qbh Qas Q4Y Qae.
Open Scope N_scope.
Lemma YiGq(owns:word 64->N->Prop)key:aligned 3 key ->Yb6 20 owns key ->forall j,j=0 \/j=8 \/j=16 ->exists b n,owns b n/\w2n b<=w2n key+j/\w2n key+j+8<=w2n b+n.
Proof.
intros Al(Size&Cover)j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _(ex_intro _ j(conj Small eq_refl)))as(b&n&O&Fit).
unfold YB in Fit;rewrite(YnA key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.
 
Lemma Y54 {F}(s:state 64 F)bs tx msg fence first owns key:Y7 s bs tx msg fence first owns ->aligned 3 key ->w2n msg+176<=w2n key ->Yb6 20 owns key ->Ycb s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(YiGq owns key Al Cover 0(or_introl eq_refl))as(b0&n0&O0&L0&H0).
destruct(YiGq owns key Al Cover 8(or_intror(or_introl eq_refl)))as(b1&n1&O1&L1&H1).
destruct(YiGq owns key Al Cover 16(or_intror(or_intror eq_refl)))as(b2&n2&O2&L2&H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key/\len=24);split;[|right;auto].
apply(Yf2j s bs tx msg fence first owns(fun b len=>b=key/\len=24)R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k(-> & ->)Seg.
destruct(proj1 G r I)as((Base&_&Wide&Contents) &Away).
pose proof(Ycw s hp _ _ _ _ Contents Base Wide c k Seg)as(_&Size&_).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold YV in*;lia.
- intros b len(-> & ->).
destruct R as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b0 n0 O0)as(B&_).
pose proof(Bounds b2 n2 O2)as(_&_&T).
split;[lia|split;[reflexivity|intros hp P]].
unfold Yo in H,P;rewrite H in P;injection P as<-;lia.
Qed.
End QcPo.
Module Qj3.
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
Import QcPo Qmq QdB QaR Qm5 QY Qap QZ.
Open Scope N_scope.
Definition Yi5 {F}(head:state 64 F)msg owns:=forall key,Yj head msg 32=panSem.Word key ->Yb6 20 owns key.
 
Definition YiGr {F}(head x:state 64 F)bs msg ev:=exists pm key,Yj x ev 112=panSem.Word pm/\Yj x pm 32=panSem.Word key/\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\
(YcL bs key \/Yj head msg 32=panSem.Word key/\aligned 3 key/\w2n msg+176<=w2n key).
Lemma Yuj {F}(head x:state 64 F)bs tx msg fence first ev owns:Yi5 head msg owns ->Y7 x bs tx msg fence first owns ->YiGr head x bs msg ev ->Yk0 bs tx msg fence first x ev.
Proof.
intros Root R(pm&key&Link&Field&Place&Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At&Al&Low)];[now left|right].
exact(Y54 x bs tx msg fence first owns key R Al Low(Root key At)).
Qed.
Lemma YiGs {F}(head x:state 64 F)bs msg ev pm parent:YH parent ->Yj x ev 112=panSem.Word pm ->Yj x pm 32=panSem.Word(parent+n2w 240)%w ->w2n ev+280<=w2n(pm+n2w 32)%w ->YiGr head x bs msg ev.
Proof.
intros(Low&High&_)Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240/\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qj3.
Module QcPp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QbbB QY Qgq Qh5 QZ QbO Qkq Qmq Qj3 Qi1 QoS.
Open Scope N_scope.
Local Opaque evaluate.
Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
 
Definition YiGt(s:S) (frames:list(word 64*word 64)) :=forall prefix p r rest,frames=List.app prefix((p,r)::rest) ->YiGr head s bs msg p \/YsX s p r rest.
Lemma YiGu s p r rest:YiGt s((p,r)::rest) <->
(YiGr head s bs msg p \/YsX s p r rest) /\YiGt s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All((p,r)::pre));cbn;now rewrite<-E.
- intros(H&T) [|a pre]q u xs E;cbn in E.
+injection E as<- <- <-;exact H.
+injection E as _ E;exact(T pre q u xs E).
Qed.
Lemma YiGv(s t:S)ev rec tail root stack tx fence first:nested_frames root stack((ev,rec)::tail) ->Yd1 s t ev rec ->Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0J bs tx msg fence first s p r) ->YiGt s((ev,rec)::tail) ->YiGt t((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(YpS _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->forall i,List.In i YayD ->Yj t u i=Yj s u i)by(intros q u I i W;exact(Obs _(Links(q,u)I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(YgYl _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in A;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u[Eq|I];[injection Eq as<- <-;lia|].
pose proof(proj1(YlG _ _ _ _ _ N q u I)).
pose proof(YgYl _ _ _ N q u(or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:Yj t p 112=Yj s p 112).
{ destruct I as[Eq|J];[injection Eq as<- <-;exact Active|].
destruct(YlG _ _ _ _ _ N p r J)as(B&_&Roof&_).
pose proof(YgYl _ _ _ N p r(or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm&k&A&B&Place&Src)|[(Tag&Ptr)|(q&u&m&pm&J&Tag&Slot&Ptr&Gap&Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _(conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold Yj;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I)by(cbn;tauto).
rewrite(Keep p r I 40)by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k&_&Bound&_).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40)by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold Yj;rewrite !High by lia;exact Same.
Qed.
Lemma YiGw(s:S)ev rec tail child top cm pm:YiGt s((ev,rec)::tail) ->Yj s child 112=panSem.Word cm ->Yj s ev 112=panSem.Word pm ->Yj s cm 32=Yj s pm 32 ->w2n child+280<=w2n(cm+n2w 32)%w ->YiGt s((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply YiGu;split;[|exact Frames].
destruct(proj1(proj1(YiGu s ev rec tail)Frames))as[(p&k&A&B&_&Src)|[(Tag&Ptr)|(q&r&m&p&I&Tag&Slot&Ptr&_&Same)]].
- rewrite Parent in A;injection A as<-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as<-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End QcPp.
Module QkG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY Qgq QbV QaF QbO Qkq Qmq QcPp Qj3 Qct Qa8.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).
Definition YoC(s:S):=forall ev rec tail,YaM s ev rec tail ->YiGt head bs msg s((ev,rec)::tail).
Lemma YiGx:Yne head ->
(forall ev,YF head ev ->Yj head ev 112=panSem.Word msg) ->
(exists key,Yj head msg 32=panSem.Word key/\aligned 3 key=true/\w2n msg+176<=w2n key) ->YoC head.
Proof.
intros(e&r&E&R&Tag)Pointer(key&Cell&A&Floor)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YlC _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply YiGu;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros[|i pre]p q rest Bad;discriminate Bad.
Qed.
Lemma Yuk(s:S)ev rec tail:YoC s ->YaM s ev rec tail ->~YsX s ev rec tail ->YiGr head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(YiGu head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.
Lemma YiGy(s:S)ev rec tail:YaM s ev rec tail ->YiGt head bs msg s((ev,rec)::tail) ->YoC s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma YiGz(s t:S)ev rec tail root stack tx fence first:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yd1 s t ev rec ->Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->Ynz bs tx msg fence first s ->YoC s ->YiGt head bs msg t((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(YiGv head bs msg s t ev rec tail root stack tx fence first N O A M(Keys ev rec tail C)(Old ev rec tail C)).
Qed.
Lemma YiH0(s t:S)child top ev rec tail root stack tx fence first:YaM s child top((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YaM t ev rec tail ->Yd1 s t ev rec ->Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->Ynz bs tx msg fence first s ->YoC s ->YoC t.
Proof.
intros C N Ct O A M Keys Old.
apply(YiGy t ev rec tail Ct).
exact(YiGv head bs msg s t ev rec tail root stack tx fence first N O A M(fun p r I=>Keys child top _ C p r(or_intror I))
(proj2(proj1(YiGu head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End QkG.
Module QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QxY Qbd9 QFa Q0m QbfE QB9 Qbcq Qdb QY QU Qgq Qh5 QZ QbV QaF QbO QJ Qkq Qmq QcPp Qj3 QkG Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(YoC head bs msg).
Local Abbreviation Keys:=(Ynz bs tx msg fence first).
Lemma YiH1(start s t:S)child top parent prev tail:YbS start s ->YaM s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yd1 s t parent prev ->Yj t parent 112=Yj s parent 112 ->Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Ptr Cell Old Targets.
refine(YiH0 head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(YpA s t parent prev _ _ More(proj1(YpS _ _ _ _ _ Sub))Obs).
Qed.
Lemma YiH2(start s t:S):YbS start s ->
(forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yd1 s t ev rec/\Yj t ev 112=Yj s ev 112) ->Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&rec&tail&root&stack& ((Act&Cur&_) &_) &Nest&Ch&_)Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A&C&Obs&Ptr).
apply(YiGy head bs msg t ev rec tail).
- exact(conj A(conj C(YpA s t ev rec _ _ Ch(proj1(YpS _ _ _ _ _ Nest))Obs))).
- exact(YiGz head bs msg s t ev rec tail root stack tx fence first(conj Act(conj Cur Ch))Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End QcPq.
Module QcPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdb QY Qfa Qb0 QaJ QZ QcW FrameIterationWork Qba QbZ QaF QcM Qbx Qa1 QQ QaK QbO Qcg Qab QaE Qcr Qm9 QJ Qac Qah QcKE Qkq QcPn QkG QcPq Qaa QaR QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import Qak Qje Qnk.
Definition YiH3 {F}(x y u:state 64 F)j pc:=
~YbP(dec_clock x)y j/\
eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
y=YjN(dec_clock x)u pc.
Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(YoC head bs msg).
Definition YiH4:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->T x ->T y/\Yj y msg 32=Yj x msg 32.
Definition YiH5:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->T x ->
(YbP(dec_clock x)y j \/
(exists pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
YiH3 x y u j pc/\reached driver head YA a/\
reached QG.entry_call start YA a/\
eval a Yaq=Some(ValWord(w2w op)) /\ ~YeK a op/\
evaluate(YA,a)=(None,u) /\ Yl y=Yl u)) ->T y/\Yj y msg 32=Yj x msg 32.
End Driver.
Theorem YiH6 input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiH5 start head cut bs tx msg fence first Live ->YiH4 start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(YbP(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YmY _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&byte&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(YkU _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(Yn _ _ _ _ _ _ At Here)as Site.
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(classic(YeK a byte))as[Test|No].
2:{ assert(Path:YiH3 x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(YbMP(dec_clock x)y(proj1 Mi)Run)as[(mid&fin&Sel&Done&Fm&FinRun& ->)|(q&v&Q&E&Y)].
- exfalso;apply NC.
destruct(YaL YI Ybu mid)as(j' &J').
apply(YBJ(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as<-;fold a in E;rewrite Call in E;injection E as<-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns&hp&old&fresh&warm&H&Al&Hi&_&_&_&Msg&Bound&_).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl LiveX)as Entry.
destruct(YiGp input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)as((EndStack&Obs) &Ptr).
destruct(YFI a u ev rec hp byte Test Fetch Mi Fr(YcE a ev rec Entry)Gap(proj1 Entry)H Hi Call)as(_&_&Keep).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
refine(YiH2 head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yep u y ev rec(f_equal(@Yy _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcPr.
Module QcPs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTY QbEy QbEx QbDa QHL Qwk Q3W Q45 QY Qag Qd2 Qj2 Qfa Qb0 QaJ QZ Qap Qmp QayX QCC Qgv QQ Qbk Qab QJ QcKH QVx QaR QN QG QkJ Qaz Qbv Qfj QSg QbDb.
Open Scope N_scope.
Import Parameters.
Local Opaque Yh guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Import HostMemory.
Lemma YiH7 {F}(s:state 64 F)ev rec a:YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n a+8<=scratchStart ->YlY ev rec a/\YeF ev rec a/\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(YcE s ev rec L)as Low.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(A:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Small|intros i I;apply A;cbn in I;lia]|split].
- split;[intros i I;apply A;cbn in I;lia|].
intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact L|split;[|reflexivity]].
intros bank c B C;destruct(proj2(proj2(proj2(proj1 L))))as(base&h&cap&fp&top&B' &_&_&_&_&Fit&_).
rewrite B in B';injection B' as<-;left;lia.
Qed.
Lemma YiH8 input ctxt s0 k s t ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(w2w op)) ->Yi0f op ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Y7 s bs tx msg fence first owns ->w2n(YE bs)+64<=w2n tx ->evaluate(YA,s)=(None,t) ->YdA s t ev rec/\Yj t ev 112=Yj s ev 112/\Yj t msg 32=Yj s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&Bs&_)End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(YcE s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y6F s ev rec Fr Gap Live)as(Class&Hand&Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply Yq;pose proof(w2n_lt hp);lia).
destruct(YiH7 s ev rec key Fr Gap Live ltac:(lia))as(Ck&Hk&Lk).
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(Y5H input ctxt s0 k s D Site)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
destruct Ar as[A|A].
+assert(C:YfJa(w2w op)=true/\Y0b(w2w op)=true).
{ change(YfJa(n2w(w2n op))=true/\Y0b(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YTi input ctxt s0 k s t ev rec _ D Site(proj2 C)Fetch M Fr Gap Live Call)|split].
*exact(YfUB input ctxt s0 k s t ev rec addr ws _ D Site(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfUB input ctxt s0 k s t ev rec key ws _ D Site(proj1 C)Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
+destruct(YfbM _ A)as(C&Pr).
split;[exact(YTi input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
*exact(YfbD input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfbD input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
- rewrite B64 in Fetch.
split;[exact(YTi input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call)|split].
+exact(YfNZ start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfNZ start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia)ltac:(right;lia)Lk Call).
- rewrite B92 in Fetch.
split;[exact(YfUJ input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+exact(YfUN input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+destruct(YKh input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.QbDb.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
apply(W key);[unfold YS5;lia|lia].
Qed.
End QcPs.
Module QcPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdb QY Qfa Qb0 QaJ QZ QcW FrameIterationWork Qba QbZ QaF QcM Qbx Qa1 QQ QaK QbO Qcg Qab QaE Qcr Qm9 QJ Qac Qah QcKE Qkq QcPn QkG QcPq Qaa QaR QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import QcPr QcPs QcKH Qj2 Qap Qaj Qb6 Qaz.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(YoC head bs msg).
Definition YiH9(other:S->word 8->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->T x ->
(YbP(dec_clock x)y j \/
(exists pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
YiH3 x y u j pc/\reached driver head YA a/\
reached QG.entry_call start YA a/\
eval a Yaq=Some(ValWord(w2w op)) /\ other a op/\
evaluate(YA,a)=(None,u) /\ Yl y=Yl u)) ->T y/\Yj y msg 32=Yj x msg 32.
End Driver.
Definition YiHA {F}(a:state 64 F)(op:word 8):=
~YeK a op/\ ~Yi0f op.
Theorem YiHB input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n tx ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiH9 start head cut bs tx msg fence first Live YiHA ->YiH4 start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
refine(YiH6 input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(classic(Yi0f byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl LiveX)as Entry.
destruct(YiH8 input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry(Ya4 x a bs tx msg fence first eq_refl owns Rt)Bound Call)as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(YiH2 head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yep u y ev rec(f_equal(@Yy _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.
End QcPt.
Module QcPu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY Qgq Qh5 QbV QjX Qta QbO Qkq QcPp Qj3 QkG Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate.
Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
 
Definition child_address(t:S)ev child fresh:=
(Yj t fresh 16=panSem.Word(n2w 2) /\Yj t child 112=Yj t fresh 40) \/exists cm,Yj t child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\
(Yj t cm 32=panSem.Word(ev+n2w 240)%w \/exists pm,Yj t ev 112=panSem.Word pm/\Yj t cm 32=Yj t pm 32).
Lemma YiHC(start a u:S)lower ev rec tail root stack:YaM a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YUX start a a u ev rec tail lower ->Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->
(forall child fresh,YaM u child fresh((ev,rec)::tail) ->child_address u ev child fresh) ->Ynz bs tx msg fence first a ->YoC head bs msg a ->YoC head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(YpS _ _ _ _ _ N))as Links.
assert(More:Yd1 a u ev rec ->YiGt head bs msg u((ev,rec)::tail)).
{ intro Obs;exact(YiGz head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out&Obs) &_)|(Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_)].
- pose proof(proj1 Out)as(E&R&_).
apply(YiGy head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(YpA a u ev rec _ _(proj2(proj2 C))Links Obs))).
- pose proof(YpA a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaM u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(YiGy head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm&Site&Gap& [Mask|(pm&Parent&Copy)])].
+apply YiGu;split;[right;now left|exact(More Obs)].
+apply YiGu;split;[left|exact(More Obs)].
exact(YiGs head u bs msg child cm ev(proj1(proj1(YaN _ _ _ N)))Site Mask Gap).
+exact(YiGw head bs msg u ev rec tail child fresh cm pm(More Obs)Site Parent Copy Gap).
Qed.
End Published.
End QcPu.
Module QcPv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY Qgq Qh5 QbV QjX Qta QbO Qkq QcPp Qj3 QkG Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate.
Import QbNh QbbB QU Qmq QZ QaJ Qks QJ QN Qah QcNZ QcNY QaF QcPu Qdb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiHD {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\
(recipient=(ev+n2w 240)%w \/exists pm,Yj a ev 112=panSem.Word pm/\Yj a pm 32=panSem.Word recipient).
Import QaR Qad Qap.
Lemma YiHE(head:S)bs tx msg fence first ev:
(exists owns,Y7 head bs tx msg fence first owns) ->Qap.YH ev ->Yg0K ev(msg+n2w 32)%w.
Proof.
intros(owns&hp&old&fresh&warm&_&_&Max&_&_&_&Size&Room&_)
(Floor&Limit&_).
change(w2n Yz)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.
Lemma YiHF(head a u:S)bs tx msg fence first ev rec tail root stack child fresh op:YaM a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yd1 a u ev rec ->Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->Ynz bs tx msg fence first a ->YoC head bs msg a ->YF u child ->YiAr a u op ->(exists owns,Y7 a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active(en&mid&ch&cm&At&Run&Exit&Act&Link&Above&Args&Supply) (owns&Rt).
unfold YF in Act;rewrite Active in Act;injection Act as<-.
assert(Bound:forall pm,Yj a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(YiGu head bs msg a ev rec tail)(Targets ev rec tail C)))as[(q&key&Eq&_&Place&_)|Saved].
- rewrite Parent in Eq;injection Eq as<-;exact Place.
- destruct(Yt5 a bs tx msg fence first ev rec tail C Old Saved)as(q&key&Eq&_&_&Place).
rewrite Parent in Eq;injection Eq as<-;exact Place. }
assert(Keep:forall z:S,Yd1 a z ev rec ->forall pm,Yj a ev 112=panSem.Word pm ->
(Yj a ev 112=panSem.Word msg ->Yj z msg 32=Yj a msg 32) ->Yj z pm 32=Yj a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(YgYl _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YiHE a bs tx msg fence first ev(ex_intro _ owns Rt) (proj1(proj1(YaN _ _ _ N))))as Safe.
destruct(Supply ev rec(proj1 C)(proj1(proj2 C)))as(Watch&ParentSlot&Quiet&Paid).
assert(Actual:YiHD a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm&Parent&Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(YaN _ _ _ N)))as(_&Limit&_).
change(w2n ev+280<=2965299200)in Limit.
rewrite Eq in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Quiet Q)as(Preserved&pm&Parent&sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right].
exists pm;split;[exact Parent|].
rewrite<-(Keep en Watch pm Parent(fun _=>eq_trans(eq_sym(Preserved bs tx msg fence first owns Rt))Root));exact Inherited. }
destruct Actual as(sender&recipient&Caller&To&Kind).
pose proof(proj2(Args sender recipient Caller To))as Field.
right;exists cm;refine(conj Link(conj Above _)).
destruct Kind as[->|(pm&Parent&Same)];[now left|right].
exists pm;split;[exact(eq_trans Ptr Parent)|].
symmetry;rewrite Field,<-Same.
exact(Keep u Obs pm Parent(fun _=>Root)).
Qed.
 
Lemma YiHG(head start a u:S)bs tx msg fence first lower ev rec tail root stack op:YaM a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YUX start a a u ev rec tail lower/\YiAs a u op ->Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->
(exists owns,Y7 a bs tx msg fence first owns) ->Ynz bs tx msg fence first a ->YoC head bs msg a ->YoC head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(YiHC head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New&_)];auto.
- intros child fresh Next.
destruct Cases as[((Ex&Obs) &_)|(New&Kind)].
+destruct Next as(A&B&Ch).
destruct(proj1 Ex)as(Act&Cur&_).
unfold YF in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(YpA a u ev rec _ _(proj2(proj2 C))
(proj1(YpS _ _ _ _ _ N))Obs)as Old.
pose proof(YlC _ _ _ _ Old _ Ch)as E.
apply(f_equal(@List.length _))in E;cbn in E;lia.
+specialize(Kind fresh(proj1(proj2 Next))).
destruct(classic(Yj u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(YiHF head a u bs tx msg fence first ev rec tail root stack child fresh op
C N(proj1 New)Ptr Root Keys Targets(proj1 Next) (proj2(proj2 Kind)NC)Address). }
destruct(proj1 Kind Tag)as(_&ch&cr&m&key&Act&Cur&_&Link&Slot&_).
destruct Next as(A&B&_);unfold YF in Act.
rewrite A in Act;injection Act as<-.
rewrite B in Cur;injection Cur as<-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QcPv.
Module QcPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QiM QY Qnj Qav Qj2 Qfa Qb0 Qan QaJ QZ Qap QbK Qps Qoo QQ Qpt Qnu QdH Qi2 Qab QJ QcKI QVx QaR QN QG Qlr QnC Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHH input ctxt s0 k a u v ev rec bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->Ymy a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(YA,a)=(None,u) ->Y8 a ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a bs tx msg fence first owns ->w2n YG<=w2n bs ->YdA a u ev rec/\Yj u ev 112=Yj a ev 112/\Yj u msg 32=Yj a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_)S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YcE a ev rec L)as Lo.
pose proof(YSl start a M(Yae guestAst _ s0 D)Site)as ReadyK.
split;[exact(proj1(Yi0j input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(YgFm input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)as(_&_&Keep).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Y6F a ev rec Fr Gap L)as(C&H&P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in*.
assert(O:w2n x=w2n ev+112)by(unfold x;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(YfYI input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(YuL a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(YfQ5 input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfQ5 input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfPn input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+exact(YfVn input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(YfNu a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(YfPP input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold YlI;cbn[YQM List.In]in I;lia.
- destruct(Ye4b a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfP1 a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+exact(YfOr a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcPw.
Module QcPx.
Import QcPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiM Qb6 QY Qav Qj2 Qb0 Qan QaJ FrameIterationWork Qba Qap QbZ QaF QbK Qaj QcM QQ QaK QbO Qai Qcw QJ Qac Qah QcKE QcPt QcPw QkG QcPq Qaa QaR QN QG Qaz Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YiHI input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop)
(before after:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->
(forall x a u ev rec op owns,Live x ->Yl a=Yl x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->before a op ->~after a op ->evaluate(YA,a)=(None,u) ->Y8 a ->Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a bs tx msg fence first owns ->YdA a u ev rec/\Yj u ev 112=Yj a ev 112/\Yj u msg 32=Yj a msg 32) ->YiH9 start head cut bs tx msg fence first Live after ->YiH9 start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_&_&_&Buf&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl LiveX)as Entry.
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y8 a)by exact(Ymp start x Yb7 cut M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap(Ya4 x a bs tx msg fence first eq_refl owns Rt))as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(YiH2 head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yep u y ev rec(f_equal(@Yy _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.
Definition YiHJ {F}(a:state 64 F)(op:word 8):=YiHA a op/\ ~Ymy a(w2n op).
Theorem YiHK input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start cut ->YC QG.entry_call start cut ->w2n(YE bs)+64<=w2n tx ->w2n YG<=w2n bs ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->YiH9 start head cut bs tx msg fence first Live YiHJ ->YiH4 start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(YiHB input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(YiHI input ctxt s0 k head cut bs tx msg fence first Live YiHA YiHJ D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
refine(YiHH input ctxt s0 k a u(w2n op)ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QcPx.
Module QcPy.
Import QcPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfL QiE Qan FrameIterationWork QbZ QaF QaK Qai QJ QcKE Qov Qsu QcPt QcPx QkG QaR QN QG Qaz Qlr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Definition YiHL {F}(a:state 64 F)(op:word 8):=YiHA a op/\ List.In(w2n op)Yfr.
Lemma YiHM {F}(a:state 64 F)(op:word 8):YiHJ a op ->
(List.In(w2n op)YgCp ->Yd9 a/\forall ev,YF a ev ->YKC(memory a)ev=true) ->YiHL a op.
Proof.
intros(Prev&No)Ranges;split;[exact Prev|].
destruct Prev as(P&Other).
assert(N:~Ykn op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(YgD1 a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgCp in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Theorem YiHN input ctxt s0 k head lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->w2n(YE bs)+64<=w2n tx ->w2n YG<=w2n bs ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->Yj5 head lower Live ->YiH9 start head(lower+1)bs tx msg fence first(payment_history Live head)YiHL ->YiH4 start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(YiHK input ctxt s0 k head(lower+1)bs tx msg fence first(payment_history Live head)D At U P Bound Low(fun x H=>Heap x(proj1 H))_).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _(conj Call End))))).
apply(YiHM a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YGv start a x(evaluate_decls_functions _ guestAst s0 D)Site eq_refl(Meter x Past On ltac:(lia) (proj2 Lx)a byte eq_refl Here Fetch(or_introl Range))).
Qed.
End QcPy.
Module QcPz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRW Quz Qi8 BBCopy Qdb QY Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QbK QaM QO7 QcM Qbx Qa1 QaK Qje Qai QaE QJ QeX QcPN QN QAa QG Qat QpF Qh9 QnR Qve QtY Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHO input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YqA start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y8 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Core)head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(Yi6o _ _(Yi8A _ _(YiBM _ _(YiBO _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(YiFa input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End QcPz.
Module QcQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi8 BBCopy Qac Qdb QY Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QaM QO7 QcM Qbx Qa1 QQ QbS QaK Qje Qab Qai QaE QJ Qaa QN QAa QG Qat Qau.
Import QcOV QcOX QwO QkQ QDh QcNX QcN7 QyZ QcLW QcOb QcOc QcOf Qt7 QjX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiHP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YzY start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y8 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiDR input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(YiDU input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
intros(_&h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e ev 112=Yj a ev 112)by(unfold Yj;now rewrite Mem).
rewrite Ptr.
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAo a u anchor ->YvB w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAn anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Start:YiDO true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDb true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDe true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(YiDi true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QcQ0.
Module QcQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qh8 QY QT Qko QLY Qfa Qb0 Qan QaJ QZ Qap QaF QbK Qaj Qwo QCC QrR QcK0 QQ QbS Qab QJ QTG QUV Qaa QN QG Qaz Qbv QcJy Qac Qqu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiHQ input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->Yw2 lower s ev rec ->
(forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->Yhzb s h ev rec lower watch) ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Low Below Memory Extra.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
pose proof(Yhzn input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
destruct(YUL s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YhzG YA s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:YhzO s ev rec watch h).
{ split;[exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
destruct(Yhzc s h z ev rec kb bs lower r watch(or_intror Below)ltac:(lia)ltac:(lia) (Extra h At E)Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)Live Body Flow ltac:(lia))as(((Stack&Obs) &Bz) &Slot).
exact(YXw z ev rec _ _ Below Stack Slot).
Qed.
Theorem YiHR input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n bs ->Yw2 lower s ev rec ->Yhzp lower s ev rec msg ->Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Sponge Memory Cells.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhz6 s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(Yhzq input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp&_&_&_&_&_&_&_&_&_&Size&First&_).
refine(YiHQ input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w
D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(YcE s ev rec St)|].
exact(conj Gap(conj(proj1 St)L)).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdE QcJm QeN Qkk Qaq.
Theorem YiHS input ctxt s0 k(s t:S)ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yw2 lower s ev rec ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->forall watch,YB base len watch ->Yhzo lower s ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L(X&Rt&All)Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own&Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(YiHQ input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch
D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory(Yhzr input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch
D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(YcE s ev rec St)|exact(conj Gap(conj(proj1 St)L))].
- unfold YB in Cell;lia.
- destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia.
Qed.
End QcQ1.
Module Qtf.
Import Qlp QcK9 QlX QcKV QcL3 Qkk QeN QcKa QcL6 Q0Y Qiu Qcu QcLJ QcOx QcPH QcPJ QcPP QTG QcPS QcPR QcPO QcPN QnR Quz QUV QcPV Qte QcL5 Qb6 Qab QbNh QaR QZ Qad Qah Qks.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QeZ Qi8 Qfr BBCopy Qdb QY QcPW Qav Qb0 QaJ QcW FrameIterationWork Qba Q4N QbZ QbV QaF Qaj QcM QjX Qbx Qa1 QQ QaK QbO QjN Qai Qcw QaE Qaf Qao QJ Qac QcPf Qov Qkq QcKD Qre Qsu QtR QeX Que Qmq QcPt QcPp QcPr Qj3 QkG QcPq QcPv QcPy Qaa QN QG Qat Quj Qau.
Import QcPz QcPG QjE QcQ0 QkQ QTG QcPV Qdz QaI QaD Qan QcL0 QcKk Qee QcKi QcK6 QcQ1 Qqu QcKP QcNl QcNc Qh8 Qku.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiHT(head x y:S)bs msg:Yl y=Yl x ->YoC head bs msg x ->YoC head bs msg y.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(Yie y x _ _ _(eq_sym Mem)Ch)as Sp.
specialize(Keep ev rec tail(conj A(conj B Sp))).
unfold YiGt,YiGr,YsX,Yj;now rewrite Mem.
Qed.
Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiHU rp rs rn ro ra rl rg:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YoC head bs msg x ->
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
YiH3 x y u j pc ->reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->YiHL a op ->evaluate(YA,a)=(None,u) ->forall ev rec tail,YaM x ev rec tail ->
(w2n op=85 ->Yi2l a bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail)) /\
(Ycr a bs tx msg fence first((ev,rec)::tail) ->Yi03 a msg((ev,rec)::tail)))).
End Duties.
Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yao a bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
Yl3 bs pl rows n bo arr tx log builder msg fence first a/\
Yom a/\Yax a/\Ybt a log.
Theorem YiHV input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->Ymg start(cut+1) ->YqA start(cut+1) ->YA4 start(cut+1) ->YzY start(cut+1) ->YiBp start(cut+1) ->payment_rejected start(cut+1) ->Yj5 head cut Live ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut+1<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi5 head msg owns) ->YiHU start head(cut+1)bs tx msg fence first(payment_history Live head)rp rs rn ro ra rl rg ->Yi1H start head(cut+1)bs rp rs rn ro ra tx rl rg msg fence first(fun x=>payment_history Live head x/\Ynz bs tx msg fence first x/\YoC head bs msg x) ->Yi3D start head(cut+1)bs tx msg fence first Live(fun x=>Ynz bs tx msg fence first x/\YoC head bs msg x) ->YiH9 start head(cut+1)bs tx msg fence first(payment_history(packet_live Live start bs tx msg fence first)head)YiHL.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps
x y j Past On Run Next((Hx&Full&Stack&Own&Order) &Hpx) ((Hy&_) &Hpy)Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(Yi3A Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(Yi3A Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc&u&b&Path&Here&Site&Fetch&WriterTest&Body&Frame)].
{ destruct(YiFv input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)as(child&rec&parent&prev&rest&Chain&Active&Cur&Obs&Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))].
exact(YiH1 head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur
Obs Ptr(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))Keys Targets). }
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof Path as(NC&Pc&End).
pose proof WriterTest as((No&_) &Writer).
pose proof(YBr(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxv _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd9(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Arena:Y8 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl(Yn _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec(or_introl eq_refl))as Packet.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yep x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in*;lia).
destruct(RootAt x Past On TimeX(proj1 Lx)a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x(proj1 Lx))as(owns&RuntimeAtX&RootQuery).
assert(Watch:YNZ a(w2n b) ->qbb a ev rec u/\(~List.In(w2n b)Ym5 ->Yj u ev 112=Yj a ev 112)).
{ intro Light;exact(YiGa input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:YNZ a(w2n b) \/(~YNZ a(w2n b) /\List.In(w2n b)Yn2)).
{ destruct(classic(YNZ a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)Yn2))as[I|Not];[exact I|].
destruct(YiGQ a _ Writer Heavy Not)as(Range&Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(YGv start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror Range)))). }
assert(Fields:Yj u ev 112=Yj x ev 112/\Yj u msg 32=Yj x msg 32).
{ destruct(classic(List.In(w2n b)Ym5))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
assert(Fa:eval a Yaq=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(YiFu input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer&Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec(w2n b)60)as[CopyOp|OtherCopy].
{ assert(Copy:Yd9 a).
{ exact(proj1(YGv start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_introl CopyOp))))). }
assert(Fa:eval a Yaq=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(YiBl input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec(w2n b)84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a Yaq=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(Yil start x bs tx msg fence first Full Stack Own)as(Resv&_).
assert(Ra:Ycr a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg&Rt&All).
exists reg;split;[exact(Ya4 x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX(conj Lx(conj Keys Targets))a u eq_refl Site Fa Body
ltac:(rewrite End in Cut;exact Cut)ev rec tail Chain Ra)as(Cache&_).
pose proof ActWarm as(e&r&aa&ak&_&_&_&Link).
pose proof(proj1(proj1 Link))as Event;unfold YF in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as<-.
destruct(Yi2u input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak
D Site(proj2 Link)Cache)as(Head&CacheGap).
exact(Yi16 input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut)Head CacheGap). }
assert(Target:Yk0 bs tx msg fence first x ev).
{ destruct(classic(YsX x ev rec tail))as[Saved|Missing].
- exact(Yt5 x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(Yuj head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yuk head bs msg x ev rec tail Targets Chain Missing). }
pose proof(YpC bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWi x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof(Ylc input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first
D Site(Yic a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec(w2n b)85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2N input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfP bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi2o input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(YfP bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(YiHR input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm FloorR Cells(Yhzw input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (Yi2D input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (Yi2M start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(YiFp input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(YiFl input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(YiFe input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(YiFZ msg 32 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(Ya4 x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(YiFP input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:Yhz4 a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:YiFM a(w2n b)ev lower msg).
{ refine(YiFQ input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfP bs tx msg fence first x a ev eq_refl Target)Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch
ValueCall ev rec Entry Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:YiFq a(w2n b)ev rec msg).
{ intros h AtH En.
exact(YiFT input ctxt s0 k lower a u h(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut)ValueCall(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfP bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(YiFO input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables(YfP bs tx msg fence first x a ev eq_refl Target)Root(YiFh input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiFn input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2(YiFr input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec(w2n b)255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yaq=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:Yi3k a ev msg).
{ destruct Fields255 as(rt&stk&rest&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&c&d&Bal&_).
exact(Yi30 x a ev msg rec eq_refl Packet(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(Yi3l input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut)CallLayout Links(YfP bs tx msg fence first x a ev eq_refl Target)Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold YNZ,Yn2 in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(YiEH input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena
bs rp rs rn ro ra tx rl rg msg fence first ActWarm(proj1(proj2(proj2 CallLayout)))
(YfP bs tx msg fence first x a ev eq_refl Target)Links Jname FloorR). }
exact(YiBU input ctxt s0 k lower a u ev rec(w2n b)bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a Yaq=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(YhzI input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first(msg+n2w 32)%w
D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap(or_intror eq_refl)). }
destruct Classify as[Light|(_&LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(YiHO input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+exact(YiFP input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112(or_introl(conj eq_refl eq_refl))).
+refine(YiHP input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold Yn2 in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:Yd9 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(YGv start a x(proj1 M)Site eq_refl(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(Yi2y start a u ev rec l(w2n b)bs tx msg fence first owns M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Buf Arena Copy Body(Ya4 x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer&Field).
exact(conj Pointer(Field(Yi2z x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr&Msg).
split;[|unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact Msg].
apply(YiHT head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->YoC head bs msg u).
{ intros((Out&Obs) &_).
refine(YiH2 head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold YF in Ap,E;rewrite E in Ap;injection Ap as<-.
rewrite Cur in Cr;injection Cr as<-;pose proof(proj1 Out)as(Et&Rt&_).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy&I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(YiF8 a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec Entry Buf Fr Gap). }
refine(YiHG head start a u bs tx msg fence first lower ev rec tail root stack(w2n b)
(conj E(conj Cur(Yie x a ev rec _ eq_refl Spill)))Nest _ Ptr Msg _(Yi0V x a bs tx msg fence first eq_refl Keys)(YiHT head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns(Ya4 x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yd9(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YNZ;do 7 right;left;exact(conj(eq_sym Q)C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y9V(w2n fp)(globals(Ybk(Ya0(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybk(Ya0(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6W start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6d _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End Qtf.
Module QtZ.
Import QcK9 QbEd QcI Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhH Qb6 Qdb Qr8 QaJ Qba QbV Qbx Qa1 QaK QJ Qac Qfm Qkq Qiu Qsu QcKV QcL1 Qtf QcPr QkG QcL0 QeN Qaa QaI QG QcF.
Open Scope N_scope.
Import ListNotations.
Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).
 
Definition YiHW(a:state 64 F)frames(byte:N) :=
(exists ws item,YbX a bs ws item/\sourceBase<=w2n ws/\Ycf a ws bs/\
(byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner/\
Ybw a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/
((byte=84 ->Ykw a bs pl rows n bo arr tx log builder msg fence first/\Yi1F a frames) /\
(byte=85 ->Yi2l a bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first frames) /\
(Ycr a bs tx msg fence first frames ->Yi03 a msg frames))).
Definition YiHX:=forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->live_history Live head x ->Ynz bs tx msg fence first x ->YoC head bs msg x ->forall a u byte,Yl a=Yl x ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w byte)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->forall ev rec tail,YaM x ev rec tail ->
((byte=84/\Ycr a bs tx msg fence first((ev,rec)::tail)) \/
(byte=85/\exists y j pc,YiH3 x y u j pc/\YbS start x/\
live_history Live head x/\Yam Yap y=true/\Live y)) ->YiHW a((ev,rec)::tail)byte.
Lemma YiHY:reached QG.entry_call start driver head ->w2n bs<=w2n log ->
(forall x,Live x ->Yao x bs pl rows n bo arr tx log builder msg fence first) ->YiHX ->Yi1H start head lower bs pl rows n bo arr tx log builder msg fence first(fun x=>payment_history Live head x/\Ynz bs tx msg fence first x/\YoC head bs msg x) /\
YiHU start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time((L&H) &Keys&Targets)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain(or_introl(conj eq_refl R)))as[(ws&item&W&B&P&_)|(Read&_)].
+refine(Yi2s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(Ya4 x a bs tx msg fence first Eq _(Tables x L)).
+exact(Read eq_refl).
- intros x y j Past On Run Next(L&H) (Ly&_)Cut Work Bank Keys Targets
pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_&_&End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia)L H Keys Targets a u 85 eq_refl(Qaa.Yn _ _ _ _ _ _ At Here)Fa Body Bound ev rec tail Chain(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws&item&W&B&P&Rows)|(_&Store)].
+destruct(Rows eq_refl)as(floor&kb&address&lo&inner&OK&Facts).
split;[exact(Yi2r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(write_guard a bs tx msg fence first((ev,rec)::tail))W B P Gap Facts OK)|].
intros ReservedAt w q(hp&_&_&_&_&Cache)p r I base len Rel d size Seg _.
pose proof(proj2(Yi2s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(Ya4 x a bs tx msg fence first eq_refl _(Tables x L))ReservedAt))as Apart.
exact(Apart hp w q(cache_transfer a(Yl a)hp w q eq_refl eq_refl eq_refl Cache)base len d size(ex_intro _ p(ex_intro _ r(conj I Rel)))Seg).
+exact(Store eq_refl).
Qed.
End Storage.
End QtZ.
Module QcQ2.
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
Import QlS QcI Qjp QhH QfM QbEm QNT QbEd Qxq Qr8 Qt6 QaD Qac Qb9 QtZ Qfm QcKZ QcK9 QcL0 QeN Qfh Qaq Qas Qae.
Open Scope N_scope.
Import ListNotations.
Lemma YiHZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:Ykw s bs pl rows n bo arr tx log builder msg fence first ->
(forall ws item,YaC s ws item ->forall c k,YZ item c k ->YV log YJ c k) ->
(Ycr s bs tx msg fence first frames ->Yi03 s msg frames) ->
(byte=84 ->Ycr s bs tx msg fence first frames) ->
(byte=85 ->exists floor kb address lo,w2n log<=lo/\
(exists inner,Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner/\
(forall q,List.In q inner ->lo<=w2n(Yx q)) /\
write_guard s bs tx msg fence first frames address inner/\
forall ws item,YaC s ws item ->forall r,List.In r inner ->forall b len c k,YZ item b len ->YZ r c k ->lo<w2n b+len ->YV b len c k)) ->YiHW bs pl rows n bo arr tx log builder msg fence first s frames byte.
Proof.
intros Head Before High Read Write.
pose proof Head as(ws&item&Gaps&_&Cache&_).
right;split;intro Byte.
- split;[exact Head|].
pose proof(High(Read Byte))as GapHigh.
destruct(Read Byte)as(owns& (hp&old&fresh&warm&_&_&_&_&TF&FM&_) &Above).
intros h w q Witness b len c k(p&r&I&Rel)Seg.
pose proof(proj2(Above p r I b len Rel))as Gap.
pose proof(cache_transfer(Yl s)s h w q eq_refl eq_refl eq_refl Witness)as W.
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
pose proof Cache as(top&_&_&_&_&K' & (_&Sl') &_&_&B' &V' &Str' &T').
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Ya8 s h top q item(conj B(conj V(conj Str(YJz _ _ _ _ _ _ T))))
(conj B'(conj V'(conj Str'(YJz _ _ _ _ _ _ T'))))_).
congruence. }
subst q;destruct(proj2(proj2(Gaps c k Seg)))as[New|Old].
+exact(GapHigh w item Cache p r I b len Rel c k Seg New).
+right;lia.
- split;[|exact High].
split;[exact Head|].
destruct(Write Byte)as(floor&kb&address&lo&Low&inner&Rows&Registered&OK&Clear).
exists ws,item,kb;split;[exact Cache|split].
+exact(Before ws item Cache).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Yt4 s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases(w2n b+len)lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.
 
 
End QcQ2.
Module QZe.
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
Import QcI QbRD Qar QLu Qxq Qr8 QbQG Qt6 QaD Qb4G QtZ Qfm QcK9 Q5k QcQ2 QcL1 QeN Qkk QaI Qaq Qas Qae.
Open Scope N_scope.
Import ListNotations.
 
 
Definition YiHa {F}(s:state 64 F)prior(region:word 64->N->Prop):=forall hp q,Yo s hp ->Ybd s hp q ->Yf8 prior(Yx q) ->Yaw region q.
Definition YiHb {F}(s:state 64 F) (frames:list(word 64*word 64))bs tx msg fence first lo b len:=
(Ycr s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\Yev s p b len) \/
(lo<w2n b+len/\exists ws item,YaC s ws item/\YZ item b len).
Lemma Y91 {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo prior:Yrx s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YRk lo prior ->exists inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner/\
(forall q,List.In q inner ->Yf8 prior(Yx q)).
Proof.
intros(rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv)Floor.
destruct(Yg7h prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YwW s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.
Theorem YiHc {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first byte:Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall ws item,YaC s ws item ->forall c k,YZ item c k ->YV log YJ c k) ->
(Ycr s bs tx msg fence first frames ->Yi03 s msg frames) ->
(byte=84 ->Ycr s bs tx msg fence first frames) ->
(byte=85 ->exists address lo prior,w2n log<=lo/\
Yrx s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YRk lo prior/\
YiHa s prior(YiHb s frames bs tx msg fence first lo)) ->YiHW bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(YiHZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address&lo&prior&Low&Live&Floor&Gap).
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _(Reg q I))|]].
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
assert(Clear:forall q,List.In q inner ->Yaw(YiHb s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m(-> & ->)Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.
Lemma YiHd {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf address msg fence first lo prior:Yrx s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YRk lo prior ->Ycr s bs tx msg fence first frames ->YiHa s prior(YiHb s frames bs tx msg fence first lo) ->YRi s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(Y91 s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
refine(Yi2q s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
intros q I b len c k Rel Seg.
exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)b len c k(or_introl(conj R Rel))Seg).
Qed.
End QZe.
Module QcQ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QmH QxY QbS5 QbRD Qkk QY Qgq Qh5 Qn9 QZ QfQ QbV QaF QbO QwS Qce Q8q QpG QlX QHx QaR QN Qa8 Qi1 Qae QoS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Definition pop_origin(u t:S)parent(hp:word 64):Prop:=
(forall b len,Yev t parent b len ->Yev u parent b len \/w2n hp<=w2n b) /\
exists l,Yj u parent 88=panSem.Word l/\Yj t parent 88=panSem.Word l/\
forall top,Yo t top ->YgEU u t l(w2n hp)top.
 
Definition YiHe(s t:S)ev bs tx msg fence first:=forall owns,Y7 s bs tx msg fence first owns ->YMY s owns ->exists more,Y7 t bs tx msg fence first more/\
(forall b len,owns b len ->more b len) /\
(forall b len,YcJ t ev b len ->~YcJ s ev b len ->more b len).
Lemma YiHf(s t:S)child top ev rec tail root stack bs tx msg fence first hp stop:YaM s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->Yuh s child top((ev,rec)::tail) ->Ysk s msg ->Yr3 s bs tx msg fence first ->Yui s ->Yo s hp ->Yo t stop ->Ya5 t ev rec ->Yd1 s t ev rec ->pop_origin s t ev hp ->YiHe s t ev bs tx msg fence first ->Ysk t msg/\Yr3 t bs tx msg fence first/\Yui t.
Proof.
intros Current Nested(_&All&_)Floor(owns&Reg&Seg)Old Ptr Stop(Et&Ct&_)Obs Origin Move.
destruct(Move owns Reg Seg)as(more&New&Sub&Add).
destruct Reg as(h&_&_&_&H&_&_&_&_&_&Room&Limit&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Advance:forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b).
{ destruct Origin as(Del&v&Pre&Post&Vec).
intros b len[I|(l&cap&Slot&Data&Size&Small&Low&Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Stop b cap Data Size Small)as[(D&C)|(Above&_)];[|now right].
left;right;exists v,cap;auto 8. }
destruct Origin as(_&l&Slot&End&Vec).
destruct(Old child top _ Current)as(_& (Big&Prior&Before) &_).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest&Eq);injection Eq as<- <- <-;exact Rest. }
assert(Full:YyC s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaN _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YpA s t ev rec _ _ C(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypo s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Only:forall e q rest,YaM t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YF in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len).
{ intros p r I;destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1X s t ev p r High Fr Above(Full p r I)). }
split.
- intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
+injection Pair as<- <-;destruct(Advance b len Item)as[A|Fresh];[|lia].
exact(Floor child top _ Current ev rec(or_intror(or_introl eq_refl))b len A).
+exact(Floor child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item)).
- split.
+exists more;split;[exact New|].
intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
*injection Pair as<- <-;destruct(classic(YcJ s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec(or_intror(or_introl eq_refl))b len A)).
-- exact(Add b len Item Fresh).
*exact(Sub b len(Seg child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item))).
+intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
*intros v d V D Cap;rewrite End in V;injection V as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d Slot D0 C0)|lia].
*split.
-- refine(Yi1b s t tail Prior _ Back).
intros p r I;destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1c s t ev p r High Fr Above(Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r(or_intror(or_intror I))a n Back));lia.
Qed.
End Cleanup.
End QcQ3.
Module QcQ4.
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
Import Qbwv Qbwj Qb6 Qbwu Qbwl Q96 QY QU QmG QZ Qap QfQ QnW QRV QQ QVl QcQ3 QeN Qkk QN Qb9k Qae Qs5 Qn9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Definition YiHg {F}(x y:state 64 F)ev:=Yj y ev 136=Yj x ev 136/\Yj y ev 88=Yj x ev 88/\
(forall tab,Yj y ev 136=panSem.Word tab ->forall i,i<=80 ->Yj y tab i=Yj x tab i) /\
(forall l,Yj y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yj y l i=Yj x l i).
Lemma YiHh {F}(x y:state 64 F)ev rec:Ycu x ev rec ->
(forall q,Yed x ev q ->memory y q=memory x q) ->YiHg x y ev.
Proof.
intros(tab&k&n&o&c&z&w&Pub&_& (_&_&_&_&Top) &_)Keep.
assert(D:Yj y ev 136=Yj x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:Yj y ev 88=Yj x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as<-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.
Lemma YiHi {F}(x y:state 64 F)ev:YiHg x y ev ->forall b len,Yev y ev b len ->Yev x ev b len.
Proof.
intros(Pub&_&Copy&_)b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite(Copy d S0)in K,N,O,C by lia.
exists d,k,n,o,c;rewrite<-Pub;auto 8.
Qed.
Lemma YiHj {F}(x y:state 64 F)ev:YiHg x y ev ->
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_&Slot&_&Copy).
assert(Log:forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite<-Slot,<-(Copy v S0 0),<-(Copy v S0 16)by auto;auto. }
split;[|exact Log].
intros b len[I|(v&c&S0&D&Size&More)].
- left;exact(YiHi x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
Lemma YiHk(s u z t:T)ev rec(hp h endhp:word 64)bs tx msg fence first:YH ev ->Ycu u ev rec ->Ycu t ev rec ->YiHg s u ev ->YiHg z t ev ->Yo z endhp ->w2n hp<=w2n h ->
(forall top,Yo t top ->w2n endhp<=w2n top) ->YhId u z ev h ->YhIu u z bs tx msg fence first ev ->Yb8 z t bs tx msg fence first ->pop_origin s t ev hp/\YhIu s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow(Del&v&Open&Close&Vec)Add Pass.
destruct(YiHj s u ev Prefix)as(Past&Pre).
destruct(YiHj z t ev Suffix)as(Back&Post).
split.
- split.
+intros b len D.
destruct(Del b len(YiHi z t ev Suffix b len D))as[Old|New].
*left;exact(YiHi s u ev Prefix b len Old).
*right;lia.
+destruct Before as(_&_&_&_&_&_&_&_&_&_& (p&d&n&c&P& (D&_&C) &_) &_).
destruct After as(_&_&_&_&_&_&_&_&_&_& (q&e&m&k&Q& (E&_&K) &_) &_).
rewrite Open in P;injection P as<-.
pose proof(proj1(Post q e k Q E K))as H;rewrite Close in H;injection H as<-.
exists v;split;[exact(proj1(Pre v d c Open D C))|split;[exact Q|]].
intros top Ptr b cap Data Size Small.
destruct(Post v b cap Q Data Size)as(_&B&L).
destruct(Vec endhp Stop b cap B L Small)as[(D0&C0)|(A&Z&Min&Extra)].
*left;exact(proj2(Pre v b cap Open D0 C0)).
*right;specialize(Grow top Ptr);split;[lia|split;[lia|split;[exact Min|]]].
destruct Extra as[Big|One];[now left|right;exact(proj2(proj2(Pre v d 1 Open D One)))].
- intros b len A Min.
destruct(YhIv u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+left;exact(Past b len Old).
+now right.
Qed.
Lemma YiHl(s t:T)ev rec hp bs tx msg fence first:YH ev ->Ycu t ev rec ->YiHg s t ev ->pop_origin s t ev hp/\YhIu s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(YiHj s t ev Same)as(Back&Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(YiHi s t ev Same b len A)|].
destruct Packet as(_&_&_&_&_&_&_&_&_&_& (q&d&n&c&P& (D&_&C) &_) &_).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.
Theorem YiHm(s u z t:T)child parent previous bs pl rows n bo arr tx log builder msg fence first frames(hp:word 64):Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,z) ->Ycu t parent previous ->YiHg s u parent ->YiHg z t parent ->
(forall h,Yo u h ->w2n hp<=w2n h) ->
(forall endhp top,Yo z endhp ->Yo t top ->w2n endhp<=w2n top) ->Yb8 z t bs tx msg fence first ->pop_origin s t parent hp/\YhIu s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf8Q u z h M Ptr Al Limit Run)as(top&P&A&Span).
exact(YiHk s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix
P(Low h Ptr) (fun last=>Grow top last P)
(YhIt u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run)
(YhIw u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run)Pass).
Qed.
End QcQ4.
Module QcQ5.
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
Import QkL Qbwv Qb6 QHf QbiJ QY QU QmG Qn9 Qap QfQ QbV QnW QRV QQ QlX QcQ3 QcQ4 QHx QeN QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma YiHn(s u:T)child top parent prev rest bs tx msg fence first:YaM s child top((parent,prev)::rest) ->Ysk s msg ->Yr3 s bs tx msg fence first ->YH parent ->Ycu u parent prev ->YiHg s u parent ->YeT s u bs tx msg fence first ->Ycr u bs tx msg fence first[(parent,prev)] /\
YjO u bs tx msg fence first parent.
Proof.
intros C Floor(owns&R&Seg)Fr Full Same Pass.
destruct(Pass owns R)as(more&Ru&Sub).
destruct(YiHj s u parent Same)as(Back&_).
assert(Both:forall b len,YcJ u parent b len ->more b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:YcJ u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists more;auto].
Qed.
Theorem YiHo(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaM s child top((parent,prev)::rest) ->Ysk s msg ->Yr3 s bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->Ycu u parent prev ->Ycu t parent prev ->mapped u ->Ya u(strlit "child")child ->Yee u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydb,u)=(None,z) ->YiHg s u parent ->YiHg z t parent ->
(forall hp h,Yo s hp ->Yo u h ->w2n hp<=w2n h) ->
(forall endhp stop,Yo z endhp ->Yo t stop ->w2n endhp<=w2n stop) ->YeT s u bs tx msg fence first ->Yb8 z t bs tx msg fence first ->YeT s t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj z msg i=Yj u msg i) /\
(forall hp,Yo s hp ->pop_origin s t parent hp) /\
YhIu s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(YiHn s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&LogSpace).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(Yg0s u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)as(Logs&Base).
destruct(YgrE u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Logs Base Run)as(Move&Words).
split.
- intros owns R;destruct(Pass owns R)as(more&U&Sub).
exists more;exact(conj(End more(Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,Yo s hp ->pop_origin s t parent hp/\YhIu s t bs tx msg fence first parent).
{ intros hp P;exact(YiHm s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]hp
Chain(or_introl eq_refl)Full M Fr Gap Ch(proj1(proj1 I))I Logs Base Run Next Prefix Suffix(fun p=>Low hp p P)Grow End). }
destruct Own as(_& (hp&_&_&_&P&_) &_).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End QcQ5.
Module QcQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QkL Qbjg Qbvc Qn9 QfQ QbV Qzt QpG QcQ3 QaR QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Lemma YiHp {F}(s t:state 64 F)ev rec bs tx msg fence first hp stop:Ycu s ev rec ->Ycu t ev rec ->Yo t stop ->Yi1Y s ev ->pop_origin s t ev hp ->YeT s t bs tx msg fence first ->
(forall b len,YcJ t ev b len ->24<=len ->YcJ s ev b len \/
(w2n msg+176<=w2n b/\exists owns,Y7 t bs tx msg fence first owns/\owns b len)) ->YiHe s t ev bs tx msg fence first.
Proof.
intros(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_) (tab&k&n&o&c&z&w&Pub&Ready&_)Ptr Big(_&l&Pre&Post&Vec)Pass Growth owns R Seg.
destruct(Pass owns R)as(more&T&Sub).
exists(fun b len=>more b len \/(YcJ t ev b len/\~YcJ s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(YgtG t bs tx msg fence first more _ T _).
intros b len[I|(A&New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v&cap&Slot&Data&Size&Small&Low& ->)].
- exact(proj1(YhGX t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D&C)|(_&_&_& [Min|One])].
+exfalso;apply New;right;exists l,cap;auto 8.
+lia.
+rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_&Back)];[contradiction|exact Back].
Qed.
End QcQ6.
Module QcQ7.
Import Qlp QcPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr QSf QxY QkL Qbwv QbvB Qbz2 Qbvd Qbz4 Qdb QY Qav Qgq Qh5 QZ QcW FrameIterationWork Qba Qap QfQ QbV Qaj QcM Qbx Qa1 QQ QaK QbO Qab Qzt Qai Qce QJ QpG QlX QcQ6 QcQ3 QHx Qkk QpD Qaa QN QG Qi1 Qae QoS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiHq(y:T)frames:packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec]tail IH];[exact(fun h=>h)|].
intros(_&Old&High);exact(conj(IH Old)High).
Qed.
Definition YiHr(x y:T)bs tx msg fence first parent prev(rest:list(word 64*word 64)):=Ycu y parent prev/\
(forall p r,List.In(p,r)rest ->YhMG x y p) /\
YeT x y bs tx msg fence first/\
(forall hp,Yo x hp ->pop_origin x y parent hp) /\
YhIu x y bs tx msg fence first parent.
Lemma YiHs input ctxt s0 k cut head bs tx msg fence first(x y:T)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->YbS start x ->YbP(dec_clock x)y j ->YuE start x ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yui x ->
(forall child rec parent prev rest,YaM x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya5 y parent prev ->Yd1 x y parent prev ->Yj y msg 32=Yj x msg 32/\YiHr x y bs tx msg fence first parent prev rest) ->Yj y msg 32=Yj x msg 32/\YuE start y/\Ysk y msg/\Yr3 y bs tx msg fence first/\Yui y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEx input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd1 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaM x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(YlG _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaN _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya5 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(Target&Parent&Keep&Pass&Origin&New).
split;[exact Target|].
pose proof Own as(_& (hp&_&_&_&Hp&_) &_).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old&_&Packet&_) & (l&Place&Slot) &_).
assert(Placed:YCH y parent prev l/\Yj y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+rewrite<-B;unfold Yj;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+rewrite<-Size;unfold Yj;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_&v&Open&Close&_);rewrite Slot in Open;injection Open as<-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Ct:YaM y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(YpA x y parent prev _ _ More(proj1(YpS _ _ _ _ _ Sub))Obs). }
pose proof Own as(owns&R&_).
destruct(Pass owns R)as(_& (stop&_&_&_&Stop&_) &_).
destruct(Order child rec _ C)as(_& (Big&_) &_).
pose proof(YiHp x y parent prev bs tx msg fence first hp stop(proj1(proj2 Packet)parent prev(or_introl eq_refl))Parent Stop Big Origin Pass New)as Move.
pose proof(YiHf x y child rec parent prev rest root _ bs tx msg fence first hp stop
C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H(Yck head x Pre))).
assert(Tail:YyC y rest).
{ refine(YfAU x y root stack0 parent prev rest hp Sub(fun p r I=>proj1(proj2 Packet)p r(or_intror I))Hp(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YVC YU(dec_clock x)y low _(proj1 Mx)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite Yq in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(YiHq y _(proj2(proj2 Post)parent prev rest Ct))as Ord.
pose proof(YhGY y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(YhME start x y(cut+1)child rec parent prev rest M(Yae _ _ _ D)U P ltac:(lia)ltac:(lia)Full C Obs St R9(conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End QcQ7.
Module QcQ8.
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
Import QkL QcQ4 QHf QbzJ Qbar QU QmG Qap QfQ QbV QnW QRV QQ QpG QlX QcQ5 QHx Qkk QN Qaq Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma YiHt(s u z:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaM s child top((parent,prev)::rest) ->Ysk s msg ->Yr3 s bs tx msg fence first ->Yui s ->YH parent ->w2n child+280<=w2n parent ->Ycu u parent prev ->mapped u ->Ya u(strlit "child")child ->Yee u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydb,u)=(None,z) ->YiHg s u parent ->YeT s u bs tx msg fence first ->Ycu z parent prev/\
(forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->forall q,YB b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(YiHn s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)as(Chain&Logs).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
split;[exact(YhMl u z parent prev h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(Yg0s u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)Logs)as(Log&Base).
destruct(Order child top _ C)as(_& (_&_&Earlier) &_).
destruct(Own)as(owns&R&Seg).
destruct(Pass owns R)as(more&Ru&Sub).
destruct Ru as(h' &_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
intros p r Old b len Part q Cell.
refine(YgXr u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run q(or_intror _)).
pose proof(Seg child top _ C p r(or_intror(or_intror Old))b len(or_introl Part))as A.
destruct(Fit b len(Sub b len A))as(_&_&Roof).
unfold YB in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(YiHj s u parent Prefix)a size Item)as Back.
pose proof(Earlier a size Back p r Old b len(or_introl Part));lia.
Qed.
End QcQ8.
Module QcQ9.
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
Import QkL Qb6 QU QmG Qap QfQ QbV QnW QRV QQ Qs5 QpG QlX QcQ5 QcQ7 QcQ8 QcQ4 QHx QaS Qkk QN Qaq Qb9k Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Definition YSH {F}(s u z:state 64 F)parent(rest:list(word 64*word 64)):=memaddrs z=memaddrs u/\
(forall low,YaJ low(globals u) ->YaJ low(globals z)) /\
(forall p,Yed u parent p ->memory z p=memory u p) /\
(forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->forall q,YB b len q ->memory z q=memory u q).
Definition YiHu {F}(s t:state 64 F)child parent prev rest bs tx msg fence first:=
(YSH s s t parent rest/\YeT s t bs tx msg fence first) \/exists u z pl rows n bo arr log builder,mapped u/\Ya u(strlit "child")child/\
Yee u parent prev bs pl rows n bo arr tx log builder msg fence first/\
evaluate(Ydb,u)=(None,z) /\
YSH s s u parent rest/\YSH s z t parent rest/\
YeT s u bs tx msg fence first/\Yb8 z t bs tx msg fence first.
Lemma YiHv(s u z:T)parent rest:YSH s u z parent rest ->forall h k,Yo u h ->w2n h<=w2n Yz ->Yo z k ->w2n h<=w2n k.
Proof.
intros(_&Grow&_)h k H Lim K.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Lim))))as(t&P&L&_).
unfold Yo in K;rewrite K in P;injection P as<-;exact L.
Qed.
Lemma YiHw(s t:T)parent prev rest bs tx msg fence first:YH parent ->Ycu s parent prev ->YSH s s t parent rest ->YeT s t bs tx msg fence first ->YiHr s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before(D&Grow&Words&Park)Pass.
pose proof(YiHh s t parent prev Before Words)as Band.
pose proof(Yns s t parent prev Before D Grow Words)as After.
refine(conj After(conj(fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(YiHl s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(YiHl s t parent prev(n2w 0)bs tx msg fence first Fr After Band)).
Qed.
Lemma YiHx(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:YaM s child top((parent,prev)::rest) ->Ysk s msg ->Yr3 s bs tx msg fence first ->Yui s ->YH parent ->w2n child+280<=w2n parent ->Ycu s parent prev ->mapped u ->Ya u(strlit "child")child ->Yee u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydb,u)=(None,z) ->YSH s s u parent rest ->YSH s z t parent rest ->YeT s u bs tx msg fence first ->Yb8 z t bs tx msg fence first ->YiHr s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D&G&Keep&Park).
pose proof Last as(D' &G' &Keep' &Park').
pose proof(YiHh s u parent prev Before Keep)as Prefix.
pose proof(Yns s u parent prev Before D G Keep)as Full.
destruct(YiHt s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged&Protected).
pose proof(YiHh z t parent prev Merged Keep')as Suffix.
pose proof(Yns z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,Yo s hp ->Yo u h ->w2n hp<=w2n h).
{ destruct Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
intros x h H K;unfold Yo in H;rewrite Ptr in H;injection H as<-.
exact(YiHv s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,Yo z h ->Yo t stop ->w2n h<=w2n stop).
{ destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf8Q u z hp M Ptr Al Limit Run)as(h&P&_&_&Hi).
intros k stop H T0;unfold Yo in H;rewrite P in H;injection H as<-.
exact(YiHv s z t parent rest Last h stop P Hi T0). }
destruct(YiHo s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move&_&Origin&Add).
refine(conj After(conj _(conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
End QcQ9.
Module QcQA.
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
Import QG1 QkL Qb4L Qb6 Qqz Qbz4 QY QZ Qap QfQ QbV Qzt QiJ Q5J QlX QcQ9 QHx QeN Qkk QN Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiHy(s u z:T)parent prev rest:Ycu s parent prev ->YSH s s u parent rest ->
(forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->Yev u p b len) ->YSH u u z parent rest ->YSH s s z parent rest.
Proof.
intros P(D&Grow&Keep&Park)Lift(Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y53 u s parent prev q(Yns s u parent prev P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y53 s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len(Lift p r Old b len Part)q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition pop_transfer {F}(en mid:state 64 F)parent prev rest bs tx msg fence first:=Ycu en parent prev/\YSH en en mid parent rest/\
YeT en mid bs tx msg fence first/\
forall p q,List.In(p,q)rest ->forall b len,Yev en p b len ->Yev mid p b len.
Lemma YiHz(en mid t:T)child parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first ->YiHu mid t child parent prev rest bs tx msg fence first ->YiHu en t child parent prev rest bs tx msg fence first.
Proof.
intros(F&First&Pass&Lift)[(Span&Rest)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Span& (D&G&W&Park) &R&End)].
- left;exact(conj(YiHy en mid t parent prev rest F First Lift Span)
(Yqf en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(YiHy en mid u parent prev rest F First Lift Span)
(conj _(conj(Yqf en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.
Lemma YiI0(s u:T)parent prev rest bs tx msg fence first:YH parent ->scratchStart<=w2n prev ->Ycu s parent prev ->YyC s rest ->
(forall p r,List.In(p,r)rest ->YH p) ->Yka s u ->Yb8 s u bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YhMG s u p) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames(High&_&D&Grow)Pass Park.
change(w2n Yz)with scratchStart in High.
assert(Span:YSH s s u parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(YeM s parent prev Full)as Pair.
destruct(YfAC s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YJH s parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->Yev u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P&Roof&_).
destruct(Older p r I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj u p 136=Yj s p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YBY u s p tab b len(eq_trans Slot Pub) (eq_sym Slot)_ A).
intros i[<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:YeT s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.
Lemma YiI1(start s u:T)child rec parent prev rest bs tx msg fence first log:YaM s child rec((parent,prev)::rest) ->YuE start s ->Yr3 s bs tx msg fence first ->YH parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->YH p) ->Yka s u ->Yb8 s u bs tx msg fence first ->YIL s u log ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev s p b len ->YetY s log b len) ->pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head(owns&R&Seg)Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiI0 s u parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)))as(Base&Size&Roof).
assert(Bound:forall hp,Yo s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yo in H;rewrite Ptr in H;injection H as<-;exact Roof. }
exact(proj2(Journal b len(fun _=>False)Base Size Bound(Clear p r Old b len Part))).
Qed.
End QcQA.
Module QcQB.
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
Import Qb6 QbP Qhr Qag Qe5 Qd2 Qf5 QbD Qap QaF QQ Qce Qac QaS QoF Qm3 QN Qgx Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiI2 {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\
(forall low,YaJ low(globals s) ->YaJ low(globals t)) /\
(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
(forall a,YeF ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb8 s t bs tx msg fence first.
Lemma YiI3 {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 t ev rec ->evaluate(YwS,s)=(None,t) ->YiI2 s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(YmF,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YnS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(YtI en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low(hp&Ptr&Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(Yi0 s(set_locals(locals s)u)_ _ _ _ _ _ Rt D Byte Keys(fun a B=>Words a ltac:(lia))).
Qed.
Lemma YiI4 {F}(x y:state 64 F)ev rec:Yl y=Yl x ->YiI2 x y ev rec.
Proof.
intros Eq;refine(conj(f_equal(@memaddrs 64 F)Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal(@globals 64 F)Eq:globals y=globals x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- intros;apply Ya4;exact Eq.
Qed.
Lemma YiI5 {F}(x y z:state 64 F)ev rec:YiI2 x y ev rec ->YiI2 y z ev rec ->YiI2 x z ev rec.
Proof.
intros(D&G&W&H&R)(D' &G' &W' &H' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))(conj(fun a B=>eq_trans(H' a B)(H a B))_)))).
intros bs tx msg fence first;apply(YeO x y z);auto.
Qed.
Lemma YiI6 {F}(z y:state 64 F)ev rec:mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YiI2 z y ev rec.
Proof.
intros M Fr Low Gap St[Eq|(h&u&H&Run&Y)].
- exact(YiI4 z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya5 u ev rec)by(change(Ya5(Yl u)ev rec);now rewrite<-Y).
exact(YiI5 z h y ev rec(YiI4 z h ev rec H)
(YiI5 h u y ev rec(YiI3 h u ev rec Mh Fr Low Gap Su Run)
(YiI4 u y ev rec Y))).
Qed.
End QcQB.
Module QcQC.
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
Import Qb6 Q45 Qap QcQB QaS QoD Qm3 QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition pop_word(ev rec a:word 64):=w2n a+8<=scratchStart \/
(w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Definition pop_tail {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\
(forall low,YaJ low(globals s) ->YaJ low(globals t)) /\
(forall a,pop_word ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb8 s t bs tx msg fence first.
Lemma YiI7 {F}(s t:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YiI2 s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap(D&G&Heap&Keep&R).
refine(conj D(conj G(conj _ R))).
intros a[B|H];[apply Heap;lia|exact(Keep a(proj1(proj2(YfNd ev rec a Fr Low Gap H))))].
Qed.
Lemma YiI8 {F}(x y z:state 64 F)ev rec:pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D&G&W&R)(D' &G' &W' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj(fun a B=>eq_trans(W' a B)(W a B))_))).
intros bs tx msg fence first;apply(YeO x y z);auto.
Qed.
Lemma YiI9 {F}(s t:state 64 F)ev rec:memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yyc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low(hp&Ptr&Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(Yi0 s t _ _ _ _ _ _ Rt D B K(fun a A=>W a(or_introl A))).
Qed.
End QcQC.
Module QcQD.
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
Import Qb6 QO6 QY QyS QTn QBr QZ Qap QakJ QakK QfQ QaF QQ QTD Qvd QRG QcQ9 QcQC QaS Qkk QN Qaq Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Definition YiIA {F}(s t:state 64 F)ev rec:=memaddrs t=memaddrs s/\
(forall low,YaJ low(globals s) ->YaJ low(globals t)) /\
(forall a,pop_word ev rec a ->
(YaJ(w2n a+8)(globals s) \/scratchStart<=w2n a) ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb8 s t bs tx msg fence first.
Lemma YiIB {F}(s t:state 64 F)ev rec:pop_tail s t ev rec ->YiIA s t ev rec.
Proof. intros(D&G&W&P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.
Lemma YiIC ev rec a i:YH ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros(Lo&Hi&_)Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_&Small&_)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YiID {F}(s t:state 64 F)ev rec r:code s=Yh ->YF s ev ->YH ev ->evaluate(YnM,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiI9 s t ev rec D B(fun k _=>Y7r s t r k C Run)_).
intros a A;apply(YLS s t ev r C Ev Run).
intros i I;apply(YiIC ev rec a i Fr A);cbn in I;lia.
Qed.
Lemma YiIE {F}(s t:state 64 F)ev rec hp empty:mapped s ->YH ev ->YF s ev ->Yo s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s ev 216=panSem.Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->YiIA s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(YiIC ev rec a j Fr A);cbn in J;lia. }
destruct(Ydgu s t M Run)as(len&N&Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)N Ev Emp Run)as(Gl&Keep).
apply YiIB;apply(YiI9 s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(YdgB s t ev hp len(n2w 0)(proj1 M)Ev Ptr Hi Lo
ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit Run)as(Keys&Span&_&_&_&Keep).
change(w2n Yz)with scratchStart in Span.
assert(Stop:Yo t(Y93 hp len))by(unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+intros l(h&Ph&Lim);unfold Yo in Ptr;rewrite Ptr in Ph;injection Ph as<-.
exists(Y93 hp len);split;[exact Stop|change(w2n Yz)with scratchStart;lia].
+intros a A H;refine(Keep a _(Away a A)).
destruct H as[(h&Ph&Lim)|High];[left|right;lia].
unfold Yo in Ptr;rewrite Ptr in Ph;injection Ph as<-;lia.
+intros bs tx msg fence first owns Rt.
refine(YFN s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
*unfold Y93,Yab;apply aligned_align.
*change(w2n Yz)with scratchStart;lia.
*now rewrite Keys,FLOOKUP_UPDATE.
*now rewrite Keys,FLOOKUP_UPDATE.
*intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.
Lemma YiIF {F}(x s t:state 64 F)parent prev rest hp:YH parent ->Ycu s parent prev ->Yo s hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->forall a,YB b len a ->YaJ(w2n a+8)(globals s)) ->YiIA s t parent prev ->YSH x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older(D&Grow&Keep&_).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(YyH s parent prev hp a(YeM s parent prev Full)Fr Ptr A)as[H|H].
+apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yz)with scratchStart;lia].
+refine(Keep a(or_intror H)(or_intror _)).
pose proof Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct H as[(_&_&S)|[->| ->]];[exact S| |];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h&_&L&B);change(w2n h<=scratchStart)in B;lia.
Qed.
End QcQD.
Module QcQE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qmf QG1 Qei Qb6 Qbz1 QbzE QY Qap QfQ QaZ QQ QdH Qs5 QwS QaE Q5J Q5S Qce QJ QcQD QcQ9 Qzh Qkk Qil Qkz Qm3 QN Qaq Qat Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Lemma YiIG(s t:S)args ev rec r:mapped s ->YH ev ->Ya5 s ev rec ->Yiw s ev ->YFQ s ev rec ->Ycu s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->globals t=globals s/\
(forall a,Yed s ev a ->memory t a=memory s a) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit(l&Slot&Place)Full Run Flow.
destruct(YhMD s t args ev rec r M Fr St Fit Run Flow)as(-> &G&_).
split;[exact G|].
destruct St as(Ev&Cur&Empty&base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest).
unfold Yiw,Ybj in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YaL YI(discard "stack_push" args)s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&j&A&L&Body&_& -> &_).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)by(exists vs;exact(conj A(conj L(YetC _ _ _ _ _ Run)))).
destruct(YDe s args body ls sh(proj1 M)Enter)as(-> &Width).
pose proof(YYG(set_locals ls(dec_clock s))z ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit)(proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Body)as Keep.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(YeM s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+assert(Apart:(forall q,Yj s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YRQ s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold YlI;lia.
+destruct(YfAo s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
apply(YiIC ev rec a 16 Fr(or_introl Below));lia.
- intros a A0;apply Keep;[unfold YlI;lia|apply(YiIC ev rec a 16 Fr(or_introl A0));lia].
Qed.
Lemma YiIH(x s u t:S)args ev rec rest r:mapped u ->YH ev ->Ya5 u ev rec ->Yiw u ev ->YFQ u ev rec ->Ycu s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart) ->YSH x s u ev rest ->evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\
YSH x s t ev rest/\forall bs tx msg fence first,Yb8 u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old(D&Grow&W&Park)Run Flow.
pose proof(Yns s u ev rec P D Grow W)as Pu.
destruct(YiIG u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G&Words&Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+now rewrite G.
+intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(Y53 u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b(Y53 s u ev rec b P W B)).
+intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold YB in A;lia.
- intros bs tx msg fence first owns Rt.
refine(Yi0 u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcQE.
Module QcQF.
Import Qad.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qb6 QbzE QbzF QY QyS QBr Qv3 Qap QfQ Qr0 QaZ QrG QQ QXc QxF Qrq QvL Qce QcQD QcQE QcQ9 QaS Qzh Qkk QN Qaq Qa8 Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Definition YiII(x s:S) (rest:list(word 64*word 64)):=forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->forall a,YB b len a ->YaJ(w2n a+8)(globals s).
Theorem YiIJ(x s t:S)p ev rec rest r hp:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->Yo s hp ->w2n hp<=scratchStart ->Yj s ev 216=panSem.Word(n2w 0) ->Yiw s ev ->YFQ s ev rec ->Ycu s ev rec ->YiII x s rest ->
(forall p0 q,List.In(p0,q)rest ->forall b len,Yev x p0 b len ->w2n b+len<=scratchStart) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YSH x s t ev rest/\forall bs tx msg fence first,Yb8 s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r
ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto)
(proj1 M)Run Flow)as(u&Data&Push).
pose proof St as(Ev&Cur& (empty&Emp) &Pl).
pose proof(YiIE s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(YiIF x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(YfTj s u ev rec hp empty M Ev Fr(or_introl Zero)Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys YoJ s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
pose proof(YfTx s u ev rec St W K)as Su.
assert(Fu:Yiw u ev).
{ unfold Yiw,Ybj,Yj in*;rewrite !W by(unfold hcell,YdJg;tauto);exact Fit. }
assert(Lu:YFQ u ev rec).
{ refine(YhMc s u ev rec _ Log);intros i[->|[->| ->]];unfold Yj.
- apply W;unfold hcell,YdJg;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,YdJg;tauto. }
assert(Args:exists args,Yzh p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists[YYb 0]|exists[YYb 1]];reflexivity. }
destruct Args as(args&Eq);rewrite Eq in Push.
destruct(YiIH x s u t args ev rec rest r(YQ _ _ _ _ Data M)Fr Su Fu Lu Full Bound Span Push Flow)as(Heap&End&Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yz)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(YeO s u t);[exact(proj2(proj2(proj2 Alloc))_ _ _ _ _)|apply Pass]].
Qed.
End QcQF.
Module QcQG.
Import QZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QkL QbzE QbzF QY QyS QBr Qap QfQ QQ Qrq QvL Q5J Qce QcQD QcQF QcQ9 Qzh Qkk QN Qaq Qa8 Q8W Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
 
Lemma YiIK(x s u v:S)ev rec rest:Ycu s ev rec ->YSH x s u ev rest ->YSH x u v ev rest ->YSH x s v ev rest.
Proof.
intros P(D&Grow&Keep&Park) (Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y53 u s ev rec q(Yns s u ev rec P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y53 s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.
Definition YZ9(s:S)ev rec:=Ya5 s ev rec/\Yiw s ev/\YFQ s ev rec/\
Yj s ev 216=panSem.Word(n2w 0).
Lemma YiIL(s t:S)ev rec:YZ9 s ev rec ->YTO s t ->parent_fields s t ev ->Yj t ev 88=Yj s ev 88 ->YZ9 t ev rec.
Proof.
intros(St&Fit&Log&Zero)Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold YAi;cbn;lia]. }
refine(conj(YfTx s t ev rec St(YfTa _ _ _ F)Keys)(conj _(conj _ _))).
- unfold Yiw,Ybj in*;rewrite !K by tauto;exact Fit.
- refine(YhMc s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.
Theorem YiIM(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=scratchStart ->YZ9 s ev rec ->Ycu s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,Yev s p b len ->w2n b+len<=w2n hp) ->w2n msg+176<=w2n hp ->
(forall a,evaluate(Yh0,s)=(None,a) ->Yj a msg 32=Yj s msg 32/\
(forall p,scratchStart<=w2n p ->memory a p=memory s p) /\
YSH s s a ev rest/\YeT s a bs tx msg fence first) ->evaluate(YjF,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yj t msg 32=Yj s msg 32/\YiHu s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(YpG Yh0 _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(YpG YUW _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(YpG YpL _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target&High&Span&Pass).
assert(H:forall i,i<=232 ->Yj a ev i=Yj s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:YZ9 a ev rec).
{ refine(YiIL s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold YAi in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:YZ9 c ev rec).
{ refine(YiIL a c ev rec Ra(fun k _=>Y7r a c None k(proj1 Ma)Account)
(YfTe a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YLS a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfTX;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yo a hp)by(unfold Yo;rewrite(YfTq Yh0 s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yo c hp)by(unfold Yo;rewrite(Y7r a c None _(proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,Yo u hp ->YiII s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold YB in Cell;change(w2n Yz)with scratchStart;lia. }
pose proof Span as(D&G&W&_).
pose proof(Yns s a ev rec Full D G W)as Fa.
pose proof(YiID a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiIF s a c ev rec rest hp Fr Fa Pa Hi(Old a Pa)(YiIB a c ev rec Tail))as Ac.
pose proof(YiIK s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc&Gc&Wc&_).
pose proof(Yns s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St&Fit&Log&Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,Yev s p d len ->w2n d+len<=scratchStart)by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(YiIJ s c t Yz4 ev rec rest r hp(or_introl eq_refl)
(YQ _ _ _ _ Account Ma)Fr Low Gap St Pc Hi Zero Fit Log Fc(Old c Pc)Bound End Flow)as(Heap&Ct&Last).
split.
{ rewrite<-Target;unfold Yj.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(YiIK s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more&Ra0&Sub).
exists more;exact(conj(Last bs tx msg fence first more(proj2(proj2(proj2 Tail))bs tx msg fence first more Ra0))Sub).
Qed.
End QcQG.
Module QcQH.
Import QY QZ.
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
Import Qb6 QO6 QB4 Qaya QkW Qb5 QGi QT QU Quw Qap QfQ QQ Qrq QbDE QaE QvL QcQG QcQ9 Qkk Qm3 QaR QN Qaq Qat Qae QAv.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Import ListNotations.
 
Lemma YiIN {F}(s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop):mapped s ->Ya s(strlit "child")child ->YH child ->YpU s child ->Ybg s child msg ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(Yh0,s)=(None,t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A&B)|(bound&account&storage&Access&_)].
- destruct(YaL YI Yh0 s)as(k&Debit).
destruct(YeYn s t child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
exact(conj(Yi0 s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a))
(conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp&old&fresh&warm&_&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_).
destruct(YUi s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_&AR&SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yi guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVZ s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaL YI(Yi guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfSc en last bs tx msg fence first owns child bound account storage ret k M Name Fr(Yiv s en bound child account storage eq_refl Access)Links(Yi0 s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))Bs Tx Msg Body Debit)as(_&Post&Keep&Write&_).
split.
+refine(Yi0 last(set_locals(locals s)last)_ _ _ _ _ _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+split;[exact Keep|].
intros a High;apply Write;intros[A|A];change(w2n hp<=scratchStart)in Hi.
*pose proof(YeYq _ _ _ AR a A);lia.
*pose proof(YeYq _ _ _ SR a A);lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiIO(s:S)ev rec(rest:list(word 64*word 64))bs tx msg fence first:=exists owns,Y7 s bs tx msg fence first owns/\
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\
forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,Yev s p b len ->owns b len.
Theorem YiIP(s t:S)child ev rec rest r hp bs tx msg fence first:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=scratchStart ->YZ9 s ev rec ->Ycu s ev rec ->Ya s(strlit "child")child ->YH child ->YpU s child ->Ybg s child msg ->YiIO s ev rec rest bs tx msg fence first ->evaluate(YjF,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yj t msg 32=Yj s msg 32/\YiHu s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links(owns&Rt&Bs&Tx&Msg&Older)Run Flow.
pose proof Rt as(h0&_&_&_&H0&_&_&_&_&FM&MF&FH&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
refine(YiIM s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia)_ Run Flow).
- intros p q I b len L.
pose proof Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(proj2(proj2(Bounds b len(Older p q(or_intror I)b len L)))).
- intros a Call.
destruct(YiIN s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)as(_&Keep&High).
split.
{ unfold Yj;apply(Keep fence(w2n first-w2n fence)_ Msg).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
*intros l(h&H&B);exists h;rewrite(YfTq Yh0 s a None(proj1 M)(or_introl eq_refl)Call);auto.
*intros w W;pose proof(YeM s ev rec Full)as Pair.
destruct(YyH s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(YJH s ev rec hp w Pair Fr Ptr W Old)as(b&len&Seg&Cell).
exact(Keep b len w(Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
*intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+intros X RX;pose proof(Yij s bs tx msg fence first owns X Rt RX)as Both.
destruct(YiIN s a child bs tx msg fence first _ M Ch Fc Rdy Links Both(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post&_).
exact(ex_intro _ _(conj Post(fun b len(I:X b len)=>or_intror I))).
Qed.
End QcQH.
Module QcQI.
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
Import Qb6 QHf Qqz Qbfv QY QZ Qap QfQ QbV QNY Qac QlX QcQ5 QcQA QcQH QcQ4 QHx QeN Qkk QaR QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Y6a {F}(s:state 64 F)parent prev rest bs tx msg fence first:=Ycr s bs tx msg fence first((parent,prev)::rest) /\
YjO s bs tx msg fence first parent.
Definition YiIQ {F}(s:state 64 F)bs tx msg fence first:=exists owns,Y7 s bs tx msg fence first owns/\
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence).
Lemma YiIR(s u:T)child rec parent prev rest bs tx msg fence first:YaM s child rec((parent,prev)::rest) ->Ysk s msg ->Yr3 s bs tx msg fence first ->
(forall p q,List.In(p,q)((parent,prev)::rest) ->YH p) ->YyC s((parent,prev)::rest) ->Yka s u ->pop_transfer s u parent prev rest bs tx msg fence first ->Y6a u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack(High&_) (Full& (D&Grow&W&_) &Pass&_).
pose proof(Yns s u parent prev Full D Grow W)as Next.
destruct(YiHn s u child rec parent prev rest bs tx msg fence first C Floor Own(Frames parent prev(or_introl eq_refl))Next(YiHh s u parent prev Full W)Pass)as(_&Logs).
split;[|exact Logs].
destruct Own as(owns&Rt&Seg);destruct(Pass owns Rt)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yz)with scratchStart in High.
assert(Back:Yev s p b len).
{ refine(YBY s u p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q(or_intror I)b len(or_introl Back)))
(Floor child rec _ C p q(or_intror I)b len(or_introl Back))).
Qed.
Lemma YiIS(en x:T)parent prev rest bs tx msg fence first:Yl x=Yl(Yfn en parent prev) ->Y6a en parent prev rest bs tx msg fence first ->Y6a x parent prev rest bs tx msg fence first/\
(YiIQ en bs tx msg fence first ->YiIO x parent prev rest bs tx msg fence first).
Proof.
intros Eq((owns&R&Seg) &Log).
assert(Pass:Yb8 en x bs tx msg fence first).
{ apply(YeO en(Yfn en parent prev)x).
- exact(proj1(YglW en parent prev bs tx msg fence first)).
- exact(Ya4 _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:Ycr x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold Yev,Yj;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold YjO,Yj;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above&Q&Rq&A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X&Rx&Bs&Tx&Msg).
destruct Chain as(Q&Rq&A).
exists(fun b n=>X b n \/Q b n).
refine(conj(Yij x bs tx msg fence first X Q(Pass X Rx)Rq)
(conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End QcQI.
Module QcQJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters SourceSemantics.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C QA4 QbK QlN QaAC Qgl QTw QgH QcQ QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ.
Import QNG QiS Qoy QeI Q1J QaI Qfq QgB QajJ Qby.
Import Qea QlH QRk QgT Qca QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import QHm Qgf Qcu.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Y52 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->Ya1 t bs pl rows n bo arr tx log builder ->forall hp stop,Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->Yax s ->Yax t.
Proof.
intros Group(_&_&_&_&_&_&_&_&G1&G2&_)hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite G1 in B;injection B as<-;rewrite G2 in U;injection U as<-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(YhK s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybn s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YeoJ s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YeoJ s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem YiIT input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ycy bs pl rows n bo arr tx log buf extra last/\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\
(Yax en ->Yax last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart)
(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjW en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeF6 input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(Yu2 en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeF9 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd7h input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(YZ0 en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
apply(Y52 en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte).
intros h0 x Ph;unfold Yo in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Import Qag QT Qjg Qii Qa7.
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Theorem YiIU input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yax s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yax t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(YeoQ bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehF Here));exact Nib. }
destruct(YiIT input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QcQJ.
Module QcQK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import extra.
Import panLang.
Import QHm Qtx Qqq Qfc Qbo QD1 Qav QT QgG QaB QbT QbJ.
Local Abbreviation account:= (Yi guestFn_get_account).
Import QcQJ Qgf Qcu.
Theorem YiIV input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yax s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yax t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycy bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yv1 in Run,At.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiIU input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycc s en eq_refl Links)Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Ycc z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\
Yax mid).
{ destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(YZ0 b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
refine(Y52 b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
exact(conj Lt(conj Ct(Ycc mid t Result W))).
Qed.
End QcQK.
Module QcQL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Local Abbreviation check:= (Yi guestFn_check_transaction).
Local Abbreviation acct:= (Yi guestFn_get_account).
Definition checked_account_tail:=match Y9R with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example YeAV:Y9R=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example YenA:prefix_target(Yfd "acct")[strlit "sender"]check=Some Y9R/\
arithmetic_prefix(Yfd "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb2R Qb2T QcEe.
Import Qbf QcQK Qgf Qcu Qah QlH Qea QgT Qcp.
Lemma YHr {F}(s t:state 64 F):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yax s ->Yax t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(YhK s t tx Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;exact(YBi s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(YhF s t hp r Mem Dom Byte R)W)].
Qed.
Theorem YiIW input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8F s tx h ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yax s ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya next(strlit "sender")key/\YC9 next tx key/\
Ycy bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yax next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct YenA as(Prefix&Pure).
destruct(YgK _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjU _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemj input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite YeAV in Sub,Seen.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Y8F en tx h).
{ apply(Yen6 s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(YhmC input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yax en).
{ apply(Ycc seen en eq_refl).
exact(YHr s seen Data(YbD _ _ _ _ Seen)
(Qbg.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiIV input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(Ycc mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcQL.
Module QcQM.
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
Import QaA Qb3 QIx Qbil QbiU Qqz Qbff QT QU Qjn Qsq Qcd QQ Qab QJ Qac Qwh QbMM QqS QaI QN Qaq QHM Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YiIX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:let Tables:=fun u:state 64 F=>Yao u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Tables s ->Yax s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yi guestFn_set_code)s YiJ en/\
mapped en/\Tables en/\Yax en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycz hp 32 a ->YB hp 32 a) /\
YgrQ s en bs tx msg fence first hp/\Yfx s en tx msg/\YqX s en bs tx msg/\
Yka s en/\YEF s en bs tx msg fence first/\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygrs s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylx _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfwR s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YMZ s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _)
(or_intror(Yki bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U)Links)as Le.
destruct(YgrR s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(Ygke s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(YnA hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc3 s hp p H Ptr)in Bound;lia].
Qed.
End QcQM.
Module QcQN.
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
Import QaA Qgf Qb3 QIx QbiU QbiV Qb6 Qqz Qbfe Qbin Qbff QY QT QU Qsq Qcd QQ Qab QJ QaV Qac QCY QcQM QiI Qaa QaI QN Qaq QHM Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition Y16(s t:state 64 F):Prop:=Yax t/\Ygka s t/\Yb8 s t bs tx msg fence first/\
YEF s t bs tx msg fence first/\Yfx s t tx msg.
Definition YiIY(s t:state 64 F)hash:Prop:=Y16 s t/\YgrQ s t bs tx msg fence first hash.
Lemma YiIZ(s x y:state 64 F)hash:YiIY s x hash ->Y16 x y ->YiIY s y hash.
Proof.
intros((_&H&P&W&C) &Hash)(L&H' &P' &W' &C').
split;[|intros owns T;exact(P' _(Hash owns T))].
exact(conj L(conj(Ygkb s x y H H')
(conj(YeO s x y _ _ _ _ _ P P')
(conj(Ygkd s x y bs tx msg fence first P W W')
(YgG s x y _ _ C C'))))).
Qed.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem YiIa pl rows n bo arr log builder(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yi guestFn_jset)x ->mapped x ->YiIY s x hash ->(forall a,Ycz hash 32 a ->YB hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y16 x y) ->
(forall b x y v hash,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->mapped x ->YiIY s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y16 x y) ->Y16 s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YiIX s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret
M R Links Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiIY s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YLs s en High)(conj _(conj Preserved C)))).
intros owns T;exact(YdY en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiJ en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaO _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiIY s x hp).
assert(Current:forall x,I x ->Yao x bs pl rows n bo arr tx log builder msg fence first).
{ intros x((_&_&P&_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L&_) &_).
apply(YiIZ s x y hp Px).
refine(conj(Ycc x y E L)(conj(YLs x y(YmE x y E))
(conj(Ya4 x y _ _ _ _ _ E)(conj _(Ygw x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygru en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(YiIZ s x y hp Px).
destruct(YgrS x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(YtM x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YLs.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Yc3 x p q H Q)in Bound;lia].
+apply(Ygke x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIZ s x y hp Px(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIZ s x y hp Px(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty)). }
exact(proj1(Move fin t(YQ _ _ _ _ Run M)Back Pfin)).
Qed.
End Publish.
End QcQN.
Module QcQO.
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
Import QaA QcQL QIx QbWW Qb6 Qbfe Qbff QY QT QFQ QFt QU QQ Qab QJ Qac Qah QcQN QbLo QaI Qm3 QN Qcu.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Lemma lookups:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y16 F bs tx msg fence first.
Lemma YiIb(x y:state 64 F):Yax x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(YHr x y E D B L)(conj _(conj _(conj _(conj _(Y5T x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(Yi0 x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl)ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold Yj;now rewrite Mem.
Qed.
Lemma YiIc(s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_&H&P&W&C)(L&Hy&Py&Wy&Cy).
exact(conj L(conj(Ygkb s x y H Hy)
(conj(YeO s x y bs tx msg fence first P Py)
(conj(Ygkd s x y bs tx msg fence first P W Wy)(YgG s x y tx msg C Cy))))).
Qed.
Theorem YiId(s t:state 64 F)key ret pl rows n bo arr log builder:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(YiIc s x y Sx(YiIb x y(proj1 Sx)E D B)). }
assert(Pt:P t).
{ refine(Y0o s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(Yl y)).
{ intros Sy;exact(Lift y(YiIc s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(_&_&Pass&_);destruct(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yx8 s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(YiIb s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End QcQO.
Module QcQP.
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
Import QY QT QQ QYS Qab QJ QaV Qah QcQO QcQN QN Qcu.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Opaque evaluate Yh guestAst.
Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y16 F bs tx msg fence first.
Definition clear_effect(s t:state 64 F):Prop:=Step s t/\Yj t tx 32=Yj s tx 32.
Lemma YiIe(s x y:state 64 F):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->clear_effect s x ->clear_effect s y.
Proof.
intros D M B(X&Cell).
split;[exact(YiIc bs tx msg fence first s x y X(YiIb bs tx msg fence first x y(proj1 X)D M B))|].
rewrite<-Cell;unfold Yj;now rewrite(f_equal fst D:memory y=memory x).
Qed.
Theorem YiIf(s t:state 64 F)ret:mapped s ->Yax s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
(forall b u v value,
(b=Yi guestFn_htab_set \/b=Yi guestFn_sk_make \/b=Yi guestFn_jdel) ->reached clear_storage s b u ->mapped u ->clear_effect s u ->evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->clear_effect s t.
Proof.
intros M L Run Writer.
refine(Yhq1 s t(clear_effect s)ret M Run _ _ _ _).
- intros x y E;exact(YiIe s x y(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros x y _;exact(YiIe s x y).
- intros b u v value Kind At Eval Prev.
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At(path_mapped _ _ _ _ M At)Prev Eval Time)as(Post&Cell).
exact(conj(YiIc bs tx msg fence first s u v(proj1 Prev)Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(YiIb bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QcQP.
Module QcQQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgf QIx Qbab Qb6 Qbfe Qb8J QY QT Q2P Qa2 QU Qdz QZ QaD QQ Qab QJ Qac Qb9 Qb8Y Qwh QcQP QcQO QiI Qb2y Qkt QiN Qb00 Ql5 QaI QaR QN Qaq Qas QaQ Qae Qbq QaW Qcp Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiIg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->Ybt s log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(J&Cap)Before After Slot T K Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yecw(Yi guestFn_jdel)s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)as[Early|(en&fin&rv&At&Ev&Ft&Pen&Te&_&Fields&_&hp&next&H&Hen&Aln&Span&BG&TG&_&_&De&Be&Jf)].
{ exact(conj(YiIb bs tx msg fence first s t Links Early Dom Byte)
(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0&_&_&_&_&_&Lim&_&TF&FM&Top&Fit&Bs&Ts&_).
assert(Se:Yj en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:Yax en).
{ refine(YMZ s en bs tx msg fence first hp next base log YJ 0 R H Hen(proj1 Span)(or_intror(conj Before After))(or_introl Own)BG TG De Be(N.le_0_l _)(or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h&outer&Ptr&Val&Rs).
change(Yj en tx 32=Word(Yx outer))in Val.
assert(A:tab=Yx outer)by congruence;subst tab.
unfold Yo in Ptr;rewrite Hen in Ptr;injection Ptr as<-.
assert(Target:exists h q,Yo en h/\Yx q=Yx outer/\YaP en h q)by(exists next,outer;auto).
assert(Pres:Yb8 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(YqH s bs tx msg fence first extra base Rt R)as Both.
apply(YdY en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YVB s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(Yf2u en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(YvN en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,Y7 s bs tx msg fence first X ->forall b len a,X b len ->w2n tx<=w2n b ->YB b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybn en tx _ _ spec Tx Member)as(pre&item&post&Fresh& ((_&Sl) &_)).
change(Yj en tx 32=Word(Yx item))in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=outer)by(apply(Ya8 en h2 next item outer Rd(proj1 Rs));congruence).
subst item;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Clear b len c k O Hit);unfold YB,YV in*;lia.
- destruct Rx as(h3&_&_&_&P3&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in P3;rewrite H in P3;injection P3 as<-.
destruct(Bounds b len O)as(_&_&End);apply Jf;unfold YB in C;lia. }
assert(P:Yo t next).
{ change(Yo(Yl t)next);rewrite Ft;change(Yo fin next).
unfold Yo;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold Yj;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(Ycc fin t Ft).
exact(Yf3T en fin bs tx msg fence first base spec _ rv Pen
ltac:(left;left;left;auto)ltac:(left;right;auto)L Member Se Me Te Ev).
- split;[|split;[|split]].
+apply YLs;split.
*intros a Hi;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c&len&Seg&C0);pose proof(YiS en next outer c len Rs Seg);unfold YB in C0;lia.
*split.
-- intros k I;exact(YbI k _(Ybx k 10)(Yi guestFn_jdel)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run).
-- split;[exact Dom|].
intros low(h&Ph&Rg);unfold Yo in H;rewrite H in Ph;injection Ph as<-.
exists next;split;[exact P|lia].
+exact(YeO s fin t bs tx msg fence first(YeO s en fin bs tx msg fence first Pres Del)
(Ya4 fin t bs tx msg fence first Ft)).
+intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia)C).
+refine(YgG s en t tx msg(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(YgG en fin t tx msg _(Ygw fin t tx msg Ft)).
exact(YgXM en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
Qed.
End QcQQ.
Module QcQR.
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
Import QaA QbZ9 Qb6 Qbfe QY QT QdI QZ Qd6 QQ Qa6 Qwh QcQP QaI QN Qaq Qaz Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiIh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->Yak bs tx ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(Lo&Hi)Key Run.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(Yjw s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(T:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YB in C;try lia.
assert(O:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YV in Away;lia. }
split.
2:{ unfold Yj;apply W;rewrite Yq by lia;lia. }
split.
- refine(YMZ s t bs tx msg fence first hp hp _(YE bs)64 0 R H T(N.le_refl _)
(or_intror(conj Lo Hi))ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+apply YLs;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+exact(YZM s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
+intros owns Rt b len O Lb a C;apply W;unfold YB in C;lia.
+exact(YgVF s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QcQR.
Module QcQS.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb8e Qbfe QY QT Q2P QU QZ QQ Qb9 Qb8g QcQP QiI QzI QaI QaxY QaR QN Qaq Qas Qbiv QnQ Qaz QaQ Qae QaW Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiIi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:let key:=YE bs in
mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->w2n key+59<=w2n tx ->Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&Bs&Ts&_&Tx&_&Group&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(Rows spec Member)as(h&r&Ptr&Val&Tr).
change(Yj s tx 24=Word(Yx r))in Val.
assert(A:Yx r=tab)by congruence.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YDQ _ _ _ 2%nat spec Tx eq_refl)as(q&AtQ& (_&Eq) &Width&_).
change(Yj s tx 24=Word(Yx q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(Yau r=52)in Width.
assert(Q:Y8m s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(Ygs5 s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:Yax t).
{ exact(Yf3u s t bs tx msg fence first base false spec tab key(n2w 1)ret R
ltac:(left;left;left;auto)ltac:(left;right;auto)Links ltac:(discriminate 1)Member Slot M T K V(or_introl Q)Run). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 t bs tx msg fence first extra/\
(forall b len a,extra b len ->YB b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(Yf3p s t bs tx msg fence first spec tab key(n2w 1)ret both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)M(YqH s bs tx msg fence first extra base Rt R)Member Q Slot T K V Run)as(Fin&Keep&_).
split;[exact(YdY t bs tx msg fence first both extra(fun b len I=>or_introl I)Fin)|].
intros b len a O;exact(Keep b len a(or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold Yj;apply(proj2(Post base R)tx 72);[left;right;auto|unfold YB;rewrite Yq by lia;lia]. }
refine(conj L(conj _(conj(fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(YoX s t hp ret M H Al Lim Run)as(Keys&top&P&_&Grow).
apply YLs;split.
+rewrite<-A in T;exact(YLl s t hp r key(n2w 1)ret(proj1 Tr)H Lim M T K V Run).
+split;[intros k I;apply Keys;cbn[Yw1 map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+unfold Yj;apply(proj2(Post base R)fence(w2n first-w2n fence));[right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros _;destruct(proj1(Post base R))as(_&_&_&_&_&_&_&_&_&_&_&_&B&D&_).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End QcQS.
Module QwA.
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
Import panLang.
Import QaA Qbiy QgK QT QSL Qb09 Qdz QaD QQ QJ QcQP QcQQ QcQR QcQS QcQN QYI QaI QN QG Qaz QCI Qcu.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Opaque evaluate Yh guestAst.
Definition YiIj {F}(start:state 64 F):Prop:=forall en t bs pl rows n bo arr tx log builder msg fence first ret,reached QG.entry_call start clear_storage en ->mapped en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Yax en ->Ybt en log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->Y16 bs tx msg fence first en t.
Theorem YiIk input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YiIj(set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links(J&Cap)Before After Run.
pose proof R as(h&_&_&_&_&_&Lim&BL&TL&MF&Ff&Fh&Bs&Ts&_).
set(key:=YE bs).
destruct(Ygs8 input ctxt s0 k en clear_storage en bs tx log D Root(reached_root _ _)Bs Ts J BL)as(Buf&Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply YlR;lia).
refine(proj1(YiIf bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu((Lu&_&Pu&_) &Cell)Eval _.
pose proof(Pu(YS bs pl rows n bo arr tx log builder fence first)R)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tu&_).
pose proof(proj1 M)as Code.
pose proof(Ym9 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(Y07 en u tx Code At Tu)as(tab&arg&_&Field&T&K&V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia)At)as Key.
exact(YiIi u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia)Field T Key V Eval).
- refine(YiIh u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu(conj Low(N.le_trans _ _(w2n tx)Gap ltac:(lia)))_ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(YXD en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
refine(YiIg u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After(eq_trans Cell Slot)Tab Arg Eval).
split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End QwA.
Module QRr.
Import Base Classical.
Import words.
Import panSem.
Import QaI Qbq Qb9 Qr1 QNG QgB QeI Qcu QlH Qea QaW QaQ Qae Qaz QY QaH Qa9 Qcp Qas.
Open Scope N_scope.
Import ListNotations.
 
Lemma Yvn {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->w2n(YE bs)+59<=w2n tx ->YdR s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&B&T&_&Bind&_&Group&_).
destruct(Links bs tx B T)as(Order&Fields&Block).
assert(Row:forall spec,List.In spec tx_rows ->exists item,Yan s tx(record_offset spec)(Yx item) /\
YaP s hp item/\Yau item=record_key_size spec).
{ intros spec I.
destruct(Ybn s tx tx_rows fresh spec Bind I)as(pre&actual&post&Ord&Slot&Width&_).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top&r&H&V&Tr).
assert(E:actual=r)by(apply(Ya8 s hp top actual r Ready(proj1 Tr));pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
subst r;exists actual;refine(conj Slot(conj(conj Ready(proj2 Tr))Width)). }
split.
- assert(I:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Row _ I)as(item&Slot&Tr&Width).
exists hp,item;refine(conj Ptr(conj Slot(conj Tr(conj Width _)))).
pose proof(Order _ _ I(proj2 Slot));lia.
- split;[|exact Block].
destruct(Row(Build_record_table 8 20 24 32) (or_introl eq_refl))as(item&Slot&Tr&Width).
exists hp,item;exact(conj Ptr(conj Slot(conj Tr Width))).
Qed.
End QRr.
Module QcQT.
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
Import QbI QbhP Qhe QbXU QCu Qbbf Qbfe QT QU Qan QS1 Qaj QgB QQ Qc5 Qab Qai QOQ QJ QaV QRr Qfc QnS Qaa QaI QN Qqq QG Qaz Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YiIl input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=Yi guestFn_get_account in
reached QG.entry_call start opt en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Yax en ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yax t/\Ygka en t/\YrT en t bs tx msg fence first/\YgRG en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yvn en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(YgpS input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))Key New Floor Run Time)as(((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt) &Pass&Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto. }
split;[|exact(conj Pass Rec)].
destruct(Ylf en bs tx msg fence first target New(proj2(proj2 Ix)))as(TK&_).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd9T input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite Yv1 in Site,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(YnK en e tx 8 20 target eq_refl TK)as Tk.
pose proof(Yn _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(YaO _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(Yis en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(YgaR input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite P0;exact(YKR en t p rv Me P0 Whole).
*apply(Ys7 en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(YfaC en t low rv(proj1 Me)A Whole).
Qed.
End QcQT.
Module QcQU.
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
Import Qjh QIx Qhe Qbuw QHV Qee QCu Qbfe QT QU Qan Qaj Qvc Qm5 QgB QQ QbS Qab Qai QJ Qah QcOi QRr QcQT Qaa QaI QN QdC QG Qaz Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiIm input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=Yi guestFn_get_account in
reached QG.entry_call start opt en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Yax en ->Ya en(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yax t/\Ygka en t/\YrT en t bs tx msg fence first/\Yfx en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yvn en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
assert(Q:YiDt en bs tx target).
{ destruct New as[S|N];[now left|right;exact(Ylf en bs tx msg fence first target N(proj2(proj2 Ix)))]. }
pose proof(proj2(YiDu input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(YiIl input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key Made Run Time)as(L&H&Pass&_).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
assert(Mode:Yd6 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2 Ix))Mode)as(Tx&Bl).
split.
2:{ exact(conj(Ygkc input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target
D Root(path_mapped _ _ _ _ Map Root)R Tx Key U P Run Time)
(conj(YhFI input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P Ix Key(or_introl Sep)Floor Run Time)Records)). }
assert(Post:Ybv t bs pl rows n bo arr tx log builder msg fence first).
{ refine(YMa input ctxt s0 k opt en en t rv(fun u=>Ybv u bs pl rows n bo arr tx log builder msg fence first)D Root(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))_ _ _ _ Run).
- intros u w Frame L.
exact(Yel u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&L)Heap.
exact(Yse u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(YfvK input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target
D(Yn _ _ _ _ _ _ Root At)U P ltac:(lia)L Floor(Ad target Key)Sep Body). }
destruct Post as((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto.
Qed.
End QcQU.
Module Qwy.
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
Import Qhe QT QU Qan Qm5 Qai QJ QcQU QcQN QaI QN QG Qaz Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiIn {F}(start:state 64 F)lower:=forall en t target rv bs pl rows n bo arr tx log builder msg fence first,reached QG.entry_call start(Yi guestFn_get_account)en ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Yax en ->Ya en(strlit "addr")target ->
(YcL bs target \/Ycb en bs tx msg fence first target) ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y16 bs tx msg fence first en t.
Lemma YiIo input ctxt s0 k lower bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=bound ->YiIn start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QcQU.YiIm input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key New Run(N.le_trans _ _ _ Le Time))as(L&H&Pass&C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End Qwy.
Module QcQV.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgf Qb3 QIx QbiU Qbic QbEg Qbab Qb6 Qbff Qbac QXe QY QT Q2P QU Qdz QZ QaD QQ Qab QJ Qwh Qb8g QcJm QcGN QiI Qb2y Qi5 QaI QaR QN Qaq Qas QaQ Qae QaW Qcu Qbiw Qhe Qb8e Qm5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition journal_row(codeWrite:bool):=if codeWrite then Y5a else Build_record_table 16 20 24 32.
Definition YiIp {F}(s:state 64 F)bs tx msg fence first key(codeWrite:bool):Prop:=if codeWrite then(exists owns,Y7 s bs tx msg fence first owns/\owns key 32) /\
(forall a,Ycz key 32 a ->YB key 32 a)else YcL bs key \/Ycb s bs tx msg fence first key.
Lemma YiIq {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->YiIp s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybt s log ->Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yax t/\Yb8 s t bs tx msg fence first/\Yfx s t tx msg/\
YEF s t bs tx msg fence first/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After(J&Cap)Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDE(Yi guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yo en next)by(unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,Y7 s bs tx msg fence first X ->X log YJ ->Y7 en bs tx msg fence first X).
{ intros X Xs O;refine(YVB s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0&os&fs&ws&Ptr&_&_&Bl&Tx&Fm&Mf&Fh&Bs&Ts&_&_&_&_&_&Bounds).
assert(L:Yax en).
{ refine(YMZ s en bs tx msg fence first hp next base log YJ 0 R H Hen(proj1 Span) (or_intror(conj Before After)) (or_introl Own)BG TG De Be(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In(journal_row codeWrite)tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:Yj en tx(record_offset(journal_row codeWrite))=Word tab).
{ pose proof R as(h1&_&_&_&H1&_&_&_&T1&F1&F2&F3&_).
unfold Yo in H1;rewrite H in H1;injection H1 as<-.
rewrite<-Slot;unfold Yj;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row Y5a];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite)Member)as(hr&r&Pr&Sr&Tr).
change(Yj en tx(record_offset(journal_row codeWrite))=Word(Yx r))in Sr.
assert(A:Yx r=tab)by congruence.
unfold Yo in Pr;rewrite Hen in Pr;injection Pr as<-.
assert(Entries:Yb8 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both(YqH s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(YdY en bs tx msg fence first both extra(fun b len I=>or_introl I)P). }
assert(Undo:Y8m en tab key).
{ destruct codeWrite.
- destruct Input as((X&Rx&O) &Q).
exact(Yf3t en tab key(Yf2r en tab key(Ygrh en bs tx msg fence first X tab next r key(Entries X Rx)O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen(proj1(L bs tx Bs Ts))_ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(Yca s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(Ycc fin t Ft).
refine(Yf3u en fin bs tx msg fence first base false(journal_row codeWrite)tab key value rv Pen
ltac:(left;left;left;auto)ltac:(left;right;auto)L ltac:(discriminate 1)Member Se Me Te Ke Ve(or_introl Undo)Ev). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(YqH s bs tx msg fence first extra base Rt R))as P.
destruct(Yf3p en fin bs tx msg fence first(journal_row codeWrite)tab key value rv both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P Member Undo Se Te Ke Ve Ev)as(Fin&_).
exact(YdY fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YWa fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+pose proof Pen as Re.
refine(YgG s en t tx msg(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(YgG en fin t tx msg _(Ygw fin t tx msg Ft)).
refine(YgXM en fin bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab rv Re(Post base R)Member ltac:(intros spec[->| ->];destruct codeWrite;cbn;lia)Se Me Te _).
left;exists key,value;auto.
+split.
*intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value a
M R Before After J Cap Member Slot T K V(reached_root _ _)Run(ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj(or_introl Low)C))))))).
*exact(YfaP _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value
M R Before After J Cap Member Slot T K V(reached_root _ _)Run).
Qed.
End QcQV.
Module QcQW.
Import QaQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb3 QbiU Qbfe QY QT QU Qdz QaD QQ Qab QJ QcQV QcQN QiI Qi5 QaI QN Qaq QnQ Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiIr {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->YiIp s bs tx msg fence first key codeWrite ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybt s log ->Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y16 bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(YiIq s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret
M R Links Input Before After Names Slot T K V Run)as(Lt&Pass&Records&W&High).
refine(conj Lt(conj(YLs s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal&Cap).
destruct R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDE(Yi guestFn_jset)s s t hp log tab key value ret M H Lim Fit Journal Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YoX en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split;[exact High|].
split.
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[Yw1 map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yo in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[unfold Yo;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.
Lemma YiIs {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yao origin bs pl rows n bo arr tx log builder msg fence first ->Yax s ->YgrQ origin s bs tx msg fence first key ->
(forall a,Ycz key 32 a ->YB key 32 a) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybt s log ->Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y16 bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key/\len=32)).
pose proof(Hash base Orig)as Both.
refine(YiIr s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M(YdY s bs tx msg fence first both base(fun b len I=>or_introl I)Both)Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End QcQW.
Module QcQX.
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
Import QG1 QkL Q23 Q7h Qqz Qbz4 QY QZ Qap QfQ QbO QiJ QcQA QcQ9 QaS QeN Qkk QN QoS Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiIt {F}(en mid:state 64 F) (child:word 64):=
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\
(forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k).
Lemma YiIu {F}(en mid:state 64 F)child(rec:word 64):YH child ->w2n rec<=w2n child ->
(forall a,w2n rec<=w2n a ->Yglv child a ->memory mid a=memory en a) ->
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->YiIt en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply YLh;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.
Lemma YiIv(en mid:T)child parent prev rest bs tx msg fence first:
(forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\Ycu en p r) ->YiIt en mid child ->memaddrs mid=memaddrs en ->
(forall low,YaJ low(globals en) ->YaJ low(globals mid)) ->YeT en mid bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YhMG en mid p) ->pop_transfer en mid parent prev rest bs tx msg fence first/\
forall p r,List.In(p,r)rest ->forall b len,Yev mid p b len ->Yev en p b len.
Proof.
intros Pack(High&_)D Grow Pass Park.
destruct(Pack parent prev(or_introl eq_refl))as(Fr&Low&Full).
assert(Span:YSH en en mid parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(YeM en parent prev Full)as Pair.
destruct(YfAC en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YJH en parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,Yev en p b len<->Yev mid p b len).
{ intros p r I b len.
destruct(Pack p r(or_intror I))as((_&Roof&_) &Base&
(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_&Order&_)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj mid p 136=Yj en p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i[32;40;48;80] ->Yj mid tab i=Yj en tab i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply High;rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
split;[exact(YBY mid en p tab b len(eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|exact(YBY en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.
Lemma YiIw(x en:T)root stack child rec parent prev rest bs tx msg fence first:nested_frames root stack((child,rec)::(parent,prev)::rest) ->YyC x((parent,prev)::rest) ->Yka x en ->pop_transfer x en parent prev rest bs tx msg fence first ->forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\Ycu en p r.
Proof.
intros N Pack(High&_) (Full& (D&Grow&W&Park) &_)p r I.
destruct(YlG _ _ _ _ _ N p r I)as(L&Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as<- <-;exact(Yns x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(YfAU x en root stack0 parent prev rest hp NP(fun a b J=>Pack a b(or_intror J))H D Grow _(fun a b c len J=>Park a b J c len)p r I).
intros a A;apply High;change(w2n Yz)with scratchStart.
destruct(YaN _ _ _ NP)as(((P&_) &_) &_);lia.
Qed.
End QcQX.
Module QcQY.
Import Qae.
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
Import QcQL QkL Qbg3 QbiV Q7h Qb6 QbiY Qbz4 QY QT QU Qcv QZ Qap QbA8 QaF QQ QJ Qah QCY QcQX QeN Qkk Qm3 QN Qaq Qbo Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition publication_frame {F}(en mid:state 64 F)child message bs tx msg fence first(frames:list(word 64*word 64)):=forall x y rv hp len key,reached Qcv.finish_body en(Yi guestFn_set_code)x ->table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yj x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->Yb8 en x bs tx msg fence first ->Yax x ->evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Yy mid=Yy y ->memaddrs mid=memaddrs y ->be mid=be y ->Yj y msg 32=Yj x msg 32/\YiIt x y child/\YeT x y bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->forall b len,Yev en p b len ->forall a,YB b len a ->memory y a=memory x a) /\
Yj y child 160=panSem.Word(n2w 0) /\Yax y.
Lemma YiIx(en mid:T)child message bs tx msg fence first frames:mapped en ->YF en child ->YH child ->Ycr en bs tx msg fence first frames ->Yax en ->returned_deposit en en mid child message ->publication_frame en mid child message bs tx msg fence first frames ->Yj mid msg 32=Yj en msg 32/\YiIt en mid child/\YeT en mid bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->YhMG en mid p) /\
Yj mid child 160=panSem.Word(n2w 0) /\Yax mid.
Proof.
intros M A Fr(owns&R&Seg)Links Ret Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgrX en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZr en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrT en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Pass:Yb8 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y6k en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(YtM en x bs tx msg fence first owns _ _ R Step Links)Body MG D B)as(Target& (Wy&Ky) &Reg&Park&Flag&L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold Yj in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Room&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply YLh;auto].
+intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(Yi0 y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
+split.
*intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
*split;[unfold Yj;now rewrite Mem|exact(YHr y mid MG D B L)].
Qed.
End QcQY.
Module QcQZ.
Import QwA QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab.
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
Import QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Lemma YiIy {F}(start en mid z:state 64 F)result child message bs pl rows n bo arr tx log builder msg fence first frames:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcv.finish_body en ->evaluate(Qcv.finish_body,en)=(result,z) ->YiIn start(clock z) ->YiIj start ->w2n(YE bs)+59<=w2n tx ->Ybt en log ->(exists floor,YbO bs tx log bo arr floor) ->YH child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ycr en bs tx msg fence first frames ->
(exists key,Yj en message 32=panSem.Word key/\
w2n child+280<=w2n(message+n2w 32)%w/\Ycb en bs tx msg fence first key) ->publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names(floor&Before&Bo&Arr&Tx&_)Fr(sp&Sp&Bound)R(owns&Rt&Seg) (addr&Target&Above&Held)x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(YaO _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as Rx.
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:YcL bs key \/Ycb x bs tx msg fence first key)by(right;exact(Yca en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:Y16 bs tx msg fence first x y).
{ refine(YiIa bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv(clock z)Mx Rx Links Code Len Addr(Yft1 start x M Base(Yn _ _ _ _ _ _ Reach At))Low Run Time _ _).
2:{ intros b u v w hash[->| ->]Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu&_&Pu&_) &_).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ At Hit))Low Gap(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx)Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(Yca x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu&_&Pu&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
refine(YiId bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiIr i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*destruct Readable as[S|N];[now left|right].
exact(Yca u i bs tx msg fence first key Pi(Yca x u bs tx msg fence first key Pu N)).
*exact(YlU Qcv.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r(Yn _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(YlU Qcv.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _.
refine(YiIs x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w
Mu Rx Lu Hash Q Before ltac:(lia)_ Slot T K V Body).
exact(YlU Qcv.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At Hit)Names). }
destruct E as(L&H&P&W&Records).
split;[exact(proj1 Records)|].
destruct(H sp(eq_trans Eq Sp))as(Mem&Keys&_).
destruct Fr as(Floor&Roof&_).
split.
- split;[intros q B;apply Mem;lia|intros k I;apply Keys;cbn in I|-*;tauto].
- split.
+intros Q T;exists Q;split;[exact(P Q T)|auto].
+split.
*intros p r I b size B q C;destruct(Seg p r I b size B)as(O&Lo).
exact(W owns(Pass owns Rt)b size O Lo q C).
*split;[|exact L].
rewrite<-Zero;unfold Yj;apply Mem;assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia.
Qed.
End QcQZ.
Module QcQa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjr QQ Qac QaS QpD QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiIz {F}(en sn mid:state 64 F):mapped en ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,mid) ->memaddrs mid=memaddrs en/\
forall low,YaJ low(globals en) ->YaJ low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite<-(f_equal globals Eq:globals sn=globals en)in A.
refine(YVC Ycs sn mid low _(proj1 Ms)_ _ _ A Run Logic.I);vm_compute;reflexivity.
Qed.
End QcQa.
Module QcQb.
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
Import QcQI QcQA QcQ4 QeN Qkk QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJ0(en mid:T)parent prev rest bs tx msg fence first:pop_transfer en mid parent prev rest bs tx msg fence first ->
(forall p r,List.In(p,r)rest ->forall b len,Yev mid p b len ->Yev en p b len) ->Y6a en parent prev rest bs tx msg fence first ->YiIQ en bs tx msg fence first ->Y6a mid parent prev rest bs tx msg fence first/\
YiIQ mid bs tx msg fence first.
Proof.
intros(Full& (_&_&Keep&_) &Pass&_)Back((owns&R&Seg) &Log) (X&RX&Bs&Tx&Msg).
destruct(YiHh en mid parent prev Full Keep)as(H&Slot&Tab&Vec).
split.
2:{ destruct(Pass X RX)as(Y&RY&Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:Yev en p b len).
{ destruct I as[E|I];[injection E as<- <-|exact(Back p r I b len Part)].
destruct Full as(tab&k&n&o&cap&z&w&Pub&_).
refine(YBY en mid parent tab b len Pub H _ Part).
intros i J;apply Tab;[now rewrite H|cbn in J;lia]. }
destruct(Seg p r I b len Old)as(O&Low);exact(conj(Sub _ _ O)Low).
- intros l data cap L D C Small Low.
rewrite(Vec l L 0(or_introl eq_refl))in D.
rewrite(Vec l L 16(or_intror eq_refl))in C.
rewrite Slot in L.
destruct(Log l data cap L D C Small Low)as(Above&Q&Rq&A).
destruct(Pass Q Rq)as(Y&RY&Sub).
split;[exact Above|exists Y;exact(conj RY(Sub _ _ A))].
Qed.
End QcQb.
Module QcQc.
Import QQX.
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
Import QbU Qao QN QT QJ Qaf Qax Q4z QjO SiteTracker QaF.
Import Qcc QadR Qcv Qpz.
Local Opaque evaluate Yh.
Local Example finish_lexical_closure:forallb(YaG YdEh Ymw)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Ymw)(functions guestAst)=true/\
excludes_site(fun _=>false)Ymw Qcv.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiJ1 {F}(en s:state 64 F):code en=Yh ->reached Qcv.finish_body en Yd5 s ->lreach Qcv.finish_body en Yd5 s.
Proof.
intros C At;destruct finish_lexical_closure as(M&G&R).
exact(YM3 _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcQc.
Module QcQd.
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
Import QYX Qqz Qdb QkW QY QU Qcv Qpz QmG QZ Qap QbV QaF QaP QQ QNY QxF QdZ Qrq QvL Qce QJ Qac QcQc QN SiteTracker Qa8 Qd3 QIe Qae Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJ2 {F}(en:state 64 F)child parent:=YpU en child/\
(forall ds a,lreach Qcv.finish_body en Yd5 ds ->memory ds=memory en ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp,Yo a hp/\w2n hp<=scratchStart).
Definition YiJ3 {F}(en:state 64 F)parent:=Ygu en parent/\Yj en parent 216=panSem.Word(n2w 0) /\
exists hp,Yo en hp/\w2n hp<=scratchStart.
Lemma YiJ4 {F}(start x en:state 64 F)child rec parent prev rest hp:YbS start x ->YaM x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->YH parent ->w2n child<=w2n parent ->Yo x hp ->w2n hp<=scratchStart ->Yka x en ->YiJ3 en parent.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&Park&_)
(A&B&Ch) (Zero&_)Fr Above Ptr Limit(High&Keys&_&Grow).
pose proof(proj1 Ex)as(E&R&_&Pl).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply High;change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(YfU8 x en child parent prev rest Pl Above Pk _ _)).
+intros i I;apply Copy;cbn in I;lia.
+intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow(w2n hp) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit))))as(h&H&_&L).
exists h;exact(conj H L).
Qed.
Lemma YiJ5 {F}(en s v:state 64 F)child parent prev p empty:mapped en ->mapped s ->reached Qcv.finish_body en Yd5 s ->YH child ->YH parent ->w2n child<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s=Yl(Yfn en parent prev) ->YiJ3 en parent ->YiJ2 en child parent ->
(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->forall i,YmO i ->Yj v parent i=Yj s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame(Pl&Zero&hp&Ptr&Lim) (Ready&Merge)Which Run.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal(@memaddrs _ _)Frame).
assert(Byte:be s=be en)by exact(f_equal(@be _ _)Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal(@globals _ _)Frame:globals s=globals(Yfn en parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:Ya5 s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b&h&cap&fp&top&P).
exists b,h,cap,fp,top;unfold Yj;rewrite Mem,!K by discriminate;exact P. }
assert(Room:YqY s parent prev)by(left;unfold Yj;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:Yo s hp)by(unfold Yo;rewrite K by discriminate;exact Ptr).
refine(YfU1 s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(Yfu7 s a child parent Ms Ch Fc Fr Above(Y8y en s child Mem Dom Byte Ready)Call).
- refine(YfU2 s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a(YiJ1 en s(proj1 M)At)Mem Call).
Qed.
End QcQd.
Module QcQe.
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
Import QcQX QbzE QbzF QY Qap QfQ QNY QdZ QvL Qac QcQb QcQd QcQI QcQA QcQH Qzh Qkk QN Qa8.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition deposit_effect {F}(en mid:state 64 F)child parent prev rest bs tx msg fence first:=YiIt en mid child/\
pop_transfer en mid parent prev rest bs tx msg fence first/\
forall p r,List.In(p,r)rest ->forall b len,Yev mid p b len ->Yev en p b len.
Lemma YiJ6(en mid x:S)child parent prev rest bs tx msg fence first:YH child ->YH parent ->w2n child+280<=w2n parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->Yl x=Yl(Yfn mid parent prev) ->YiJ3 en parent ->Yiw en parent ->YFQ en parent prev ->Y6a en parent prev rest bs tx msg fence first ->YiIQ en bs tx msg fence first ->Yiw x parent/\YFQ x parent prev/\Ycu x parent prev/\
Ygu x parent/\Yj x parent 216=panSem.Word(n2w 0) /\
Y6a x parent prev rest bs tx msg fence first/\YiIO x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap((High&Keys) &Transfer&Back)Eq((b&sp&cap&fp&top&W) &Z&_)Fit Log Res Roots.
destruct(YiJ0 en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm&Root).
destruct(YiIS mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx&Own).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->Yj x parent i=Yj en parent i).
{ intros i I;unfold Yj;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold Yiw,Ybj;rewrite !Keep by lia;exact Fit|split].
- refine(YhMc en x parent prev _ Log);intros;apply Keep;lia.
- split.
+refine(Yns en x parent prev Full(eq_trans(f_equal memaddrs Eq)D)_ _).
*intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Eq:globals x=globals(Yfn mid parent prev)).
cbn[Yfn set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;rewrite Mem;now apply Cells.
+refine(conj _(conj(eq_trans(Keep 216 ltac:(lia))Z)(conj Rx(Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(Yfn mid parent prev)).
cbn[Yfn set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
Qed.
End QcQe.
Module QcQf.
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
Import QaA Qgf Qb6 Qbfv QNY Qfq Qku Qac QRr QaI QN Qaz QaQ Qae Qcp Qcu.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJ7 {F}(en:state 64 F)bs tx msg fence first:=exists pl rows n bo arr log builder,Yet en bs pl rows n bo arr tx log builder msg fence first.
Lemma YiJ8(en x:S)parent prev bs pl rows n bo arr tx log builder msg fence first:Yao en bs pl rows n bo arr tx log builder msg fence first ->Yax en ->w2n(YE bs)+59<=w2n tx ->Yl x=Yl(Yfn en parent prev) ->YiJ7 x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=Yfn en parent prev).
assert(U:Yax u).
{ intros b t B T;unfold u,Yfn in B,T;cbn[set_global set_globals globals]in B,T;rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yo en h ->Yo u h).
{ intros h H;unfold Yo,u,Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(YhF en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(YhF en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yao x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya4 u x bs tx msg fence first Eq O(proj1(YglW en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(Yvn x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc u x Eq U)Gap).
- split.
+exact(Yi1t x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1t x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End QcQf.
Module QcQg.
Import Qad.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbbU Qb6 QbzE QbzF QY Qap QfQ QaF QQ QvL Qce QcQD QcQE QcQF QcQ9 QcQC Qzh Qkk QN Qa8 QbbT Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import lemmas.
Import extra.
Import ListNotations.
Lemma YiJ9(x s t:S)ev rec rest r hp:mapped s ->YH ev ->Ya5 s ev rec ->Yo s hp ->w2n hp<=scratchStart ->Yiw s ev ->YFQ s ev rec ->Ycu s ev rec ->YiII x s rest ->
(forall p q,List.In(p,q)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart) ->evaluate(YIH,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YSH x s t ev rest/\forall bs tx msg fence first,Yb8 s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(u&z&Mu&G&Du&Bu&Clear&Push&End).
assert(Slots:forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J;apply YfTX;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:Ya5 u ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:Yiw u ev)by(unfold Yiw,Ybj in*;rewrite !Slots by tauto;exact Fit).
assert(Lu:YFQ u ev rec)by(refine(YhMc s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(YiI9 s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(YiIC ev rec a i Fr A);cbn in I;lia. }
pose proof(YiIF x s u ev rec rest hp Fr Full Ptr Hi Old(YiIB s u ev rec Pre))as Span.
destruct(YiIH x s u z[Var Local(strlit "av")]ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)as(Heap& (D&Grow&W&Park) &Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold YSH;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z),
(f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(YeO s z t);[apply(YeO s u z)|].
+exact(proj2(proj2(proj2 Pre))_ _ _ _ _).
+apply Pass.
+exact(Ya4 z t _ _ _ _ _ End).
Qed.
End QcQg.
Module QcQh.
Import QZ QY.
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
Import Qb6 QHf QbzJ Qbar QyS QU QBr QUT Qv3 QmG Qap QfQ QnW QRV QQ QxF QvL QcQg QcQG QcQF QcQ9 QeN Qkk QN Qaq Qb9k QbbT Qae Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJA(s c:T)child ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->YZ9 s ev rec ->Ycu s ev rec ->Ycr s bs tx msg fence first[(ev,rec)] ->YjO s bs tx msg fence first ev ->evaluate(Ydb,s)=(None,c) ->Yj c msg 32=Yj s msg 32/\YZ9 c ev rec/\Ycu c ev rec/\
exists hp stop,Yo s hp/\Yo c stop/\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
destruct(Yf8Q s c h M Ptr Al Limit Run)as(stop&H&_&Span).
change(w2n h<=scratchStart)in Limit.
destruct(Yg0s s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia)Space)as(Log&Base).
pose proof(YgXr s c child ev rec bs pl rows n bo arr tx log builder msg fence first[(ev,rec)]Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold Yj;apply W;left;left;left;left;right;right;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(YhMl s c ev rec h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(YiIL s c ev rec Ready(pre_keys Ydb s c None(proj1 M)ltac:(cbn;tauto)Run)_ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.
Lemma YiJB(s t:T)p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YZ9 s ev rec ->Ycu s ev rec ->Ycr s bs tx msg fence first((ev,rec)::rest) ->YjO s bs tx msg fence first ev ->
(p=Yld \/p=Yzs) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yj t msg 32=Yj s msg 32/\YiHu s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full(owns&R&Seg)Space Which Run Flow.
assert(Arms:exists tail,p=Seq Ydb tail/\(tail=Yue \/tail=YIH)).
{ destruct Which as[->| ->];[exists Yue|exists YIH];split;auto;reflexivity. }
destruct Arms as(tail& -> &Cases).
destruct(YpG Ydb tail _ _ _
ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto)
(proj1 M)Run Flow)as(c&Merge&Tail).
assert(Chain:Ycr s bs tx msg fence first[(ev,rec)]).
{ exists owns;split;[exact R|];intros p q[Eq|[]];apply(Seg p q);now left. }
destruct(YiJA s c child ev rec bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain Space Merge)as(Target& (St&Fit&Log&Zero) &Fc&hp&top&Ptr&H&Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,Yev s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h&_&_&_&Hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:YiII s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold YB in A.
exists top;split;[exact H|change(w2n Yz)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,Yev s p b len ->w2n b+len<=scratchStart)by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(YQ _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\YSH s c t ev rest/\forall bs tx msg fence first,Yb8 c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(YiIJ s c t Yue ev rec rest r top(or_intror eq_refl)Mc Fr Low Room St H(proj2 Span)Zero Fit Log Fc Old Roof Tail Flow).
- exact(YiJ9 s c t ev rec rest r top Mc Fr St H(proj2 Span)Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap&End&Pass).
split.
{ pose proof R as(h&_&_&_&P&_&_&_&_&_&MF&FH&_).
unfold Yo in P;rewrite Ptr in P;injection P as<-.
rewrite<-Target;unfold Yj;apply Heap;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _(conj End(conj _(Pass _ _ _ _ _)))))))).
- unfold YSH;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End QcQh.
Module QcQi.
Import SiteTracker.
Import Qcc.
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
Import asm.
Import panLang.
Import QY QU QN4 Qjr Qcv Qpz Qcx QcZ Qpj QNY QJ Qac Qby QN.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Local Opaque Yh.
Lemma YiJC {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->exists x u,eval s e=Some x/\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
 
Theorem YiJD {F} (s t:state 64 F)child rec parent previous msg result:code s=Yh ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->YiM s rec parent previous(n2w 2)msg ->evaluate(finish_body,s)=(Some result,t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->exists en mid,lreach finish_body s Ycs en/\ Yl en=Yl s/\
Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")msg/\
evaluate(Ycs,en)=(None,mid) /\
Yj mid rec 8=panSem.Word previous/\
exists u last,reached finish_body s Yd5 u/\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg/\
Yl u=Yl(Yfn mid parent previous) /\
evaluate(Yd5,u)=(Some result,last) /\ Yl last=Yl t/\
Ya u(strlit "child_mark")(Yaa(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Yaa(memory s)rec 56).
Proof.
intros Code Flow Rec Child(Parent&Prev&Kind&Msg)E Out.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
pose proof(SiteTracker.lr0 finish_body s)as Path.
destruct(YiJC _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YiJC _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YiJC _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YiJC _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YEC st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybp s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybp s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybp s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybp s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YiJC _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Site:lreach finish_body s Ycs entry)by(exact(lrs _ _ _ _ _ _ Path(l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with Ycs in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(Ycs,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v& ->)|(v& ->)].
- exact(YbM9 _ creation_prefix_returns _ _ _ Pre).
- exact(Yf3X entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(YlD(strlit "rec")Ycs eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(YlD(strlit "parent")Ycs eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbNW _ _ _ rest mid _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbNW _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>pose proof(proj2(Yb6E ds last _(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Code)Dispatch))as G;assert(DoneFrame:Yl t=Yl last)by congruence;pose proof(f_equal(@globals 64 _)DoneFrame:globals t=globals last)as DoneG;rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>exact(Yme _ _ _ _(QU.Ybe ps _ _(n2w 8)Rm)Read)end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(YlD key Ycs eq_refl _ _ _ Pre I)end;unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcQi.
Module QcQj.
Import SiteTracker.
Import Qby QbQz.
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
Import QcQi QY QU QRo Qjr Qcv Qpz QcZ QaF QQ QNY Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJE {F}(en s:state 64 F)child rec parent prev(kind:word 64)message:=
(kind<>n2w 2/\Yl s=Yl(Yfn en parent prev) /\
Ya s(strlit "out_start")(Yaa(memory en)rec 72) /\
Ya s(strlit "out_size")(Yaa(memory en)rec 80)) \/
(kind=n2w 2/\exists sn mid,lreach Qcv.finish_body en Ycs sn/\Yl sn=Yl en/\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\
evaluate(Ycs,sn)=(None,mid) /\Yj mid rec 8=panSem.Word prev/\
Yl s=Yl(Yfn mid parent prev)).
Lemma YiJF(x s:S)parent prev empty:Yl s=Yl(Yfn x parent prev) ->FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(Yfn x parent prev)).
cbn[Yfn set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.
Lemma YiJG(en z:S)child rec parent prev kind message result empty:mapped en ->YF en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YiM en rec parent prev kind message ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->exists s last,reached Qcv.finish_body en Yd5 s/\
YF s parent/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
Ya s(strlit "child")child/\Ya s(strlit "kind")kind/\Ya s(strlit "msg")message/\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\
YiJE en s child rec parent prev kind message/\
evaluate(Yd5,s)=(Some result,last) /\Yl last=Yl z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YiJD en z child rec parent prev message result(proj1 M)Flow R A Link Run Keep)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Slot&s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+apply(YiJF mid s parent prev empty Frame).
rewrite(Ye0y sn mid None(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ Path)))Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL en z child rec parent prev kind message result OK R A Link NC Run)as(s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_&_&_&_&Off&Size&_).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj(YiJF en s parent prev empty Frame Empty)(conj(or_introl(conj NC(conj Frame(conj Off Size))))(conj Call End))))))))).
Qed.
End QcQj.
Module QcQk.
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
Import QkL Qb6 Qbfv QEM QY QDA QNY Qs5 Qac QcQ9 QaS Qkk QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma YiJH(en x v:T)child parent prev rest bs tx msg fence first:Yl x=Yl(Yfn en parent prev) ->YiHu x v child parent prev rest bs tx msg fence first ->YiHu en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,YaJ low(globals en) ->YaJ low(globals x)).
{ intros low(h&Ptr&Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(Yfn en parent prev)).
cbn[Yfn set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,YeT x t bs tx msg fence first ->YeT en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(Ya4 _ _ bs tx msg fence first Frame).
exact(proj1(YglW en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,Yev en p b len ->Yev x p b len).
{ unfold Yev,Yj;now rewrite Mem. }
assert(Span:forall u,YSH x x u parent rest ->YSH en en u parent rest).
{ intros u(D&Grow&Words&Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite<-Mem;apply Words.
unfold Yed,YxY,YQt,Yj;now rewrite Mem.
- intros p r I b len L q Q;rewrite<-Mem;exact(Park p r I b len(Rel p b len L)q Q). }
destruct Paths as[(H&R)|(u&z&pl&rows&n&bo&arr&log&builder&M&C&Idx&Run&H& (D&G&W&P) &R&Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _(conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len(Rel p b len L))))).
Qed.
End QcQk.
Module QcQl.
Import QcQe QcQf QcQI Qa8 QbzE QbzF.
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
Import QSf QkL QHf QkW Qb5 QY QU QUT Qap QfQ QaF QQ QNY QxF Qfq QdZ Qrq Qac QcQG QcQd QcQA QcQh QcQH QcQ9 QcQj QcQk Qzh QeN Qkk QaR QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiJI {F}(en x:state 64 F) (kind:word 64) (p:prog 64)child parent prev(rest:list(word 64*word 64))bs tx msg fence first:=kind=n2w 2 ->exists mid,Yl x=Yl(Yfn mid parent prev) /\
Yj mid msg 32=Yj en msg 32/\
deposit_effect en mid child parent prev rest bs tx msg fence first/\
((p=YjF/\YpU mid child/\Ybg mid child msg) \/
((p=Yld \/p=Yzs) /\YiJ7 x bs tx msg fence first)).
Lemma YiJJ(en s x v:S)child rec parent prev rest bs tx msg fence first kind message empty p o:mapped x ->YH child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->YiJE en s child rec parent prev kind message ->Yl x=Yl s ->Ya x(strlit "child")child ->YiJ3 en parent ->YiJ2 en child parent ->
(p=YjF \/p=Yld \/p=Yzs) ->evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Yiw en parent ->YFQ en parent prev ->Ycu en parent prev ->Y6a en parent prev rest bs tx msg fence first ->YiIQ en bs tx msg fence first ->Ybg en child msg ->
(forall u:S,Yl u=Yl(Yfn en parent prev) ->YiJ7 u bs tx msg fence first) ->YiJI en x kind p child parent prev rest bs tx msg fence first ->Yj v msg 32=Yj en msg 32/\YiHu en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow
Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,Yl x=Yl(Yfn mid parent prev) /\
Yj mid msg 32=Yj en msg 32/\
deposit_effect en mid child parent prev rest bs tx msg fence first/\
((p=YjF/\YpU mid child/\Ybg mid child msg) \/
((p=Yld \/p=Yzs) /\YiJ7 x bs tx msg fence first))).
{ destruct Switch as[(_&A&_)|(K&_)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x(eq_trans Eq A)))]. }
destruct Middle as(mid&Sw&Target&Effect&Arms).
destruct(YiJ6 en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero& (Chain&Space) &Owned).
assert(Ready:YZ9 x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YF in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YF;now rewrite G. }
assert(Body:Yj v msg 32=Yj x msg 32/\YiHu x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad&R&L)|(Good&Success)].
- pose proof(Ynw mid x child msg(f_equal memory Sw)L)as Links.
pose proof(Y8y mid x child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_& (hp&_&_&_&Ptr&_&Hi&_) &_).
subst p;exact(YiIP x v child parent prev rest o hp bs tx msg fence first
M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl&rows&n&bo&arr&log&builder&H).
exact(YiJB x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch(conj(proj1 Ready)H)Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final&Body).
split;[rewrite Final,<-Target;unfold Yj;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(YiHz en mid v child parent prev rest bs tx msg fence first(proj1(proj2 Effect))
(YiJH mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End QcQl.
Module QcQm.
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
Import Qa2 Qv3 QZ Qap QbU Qbt QaF QQ QJ QcQC QoD QN QQ3 QbX.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yso)Yyc=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)Yyc=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiJK(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->evaluate(Yi6,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
refine(YiI9 s t ev rec Dom Be _ _).
- intros k I;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ I)s t _(proj1 M)Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.
Lemma YiJL(s t:S)ev rec:mapped s ->w2n rec+104<=w2n ev ->Yw0 s scratchStart(w2n rec) ->evaluate(Yso,s)=(None,t) ->YH ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YiI9 s t ev rec Dom Be _ _).
- intros k I;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)s t _(proj1 M)Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(Ydfz s t scratchStart(w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcQm.
Module QcQn.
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
Import QbwT QY QyS Qag QU QUT Qcc Qcv Qpz Qv3 QmG Qap QaF QJv QQ QxF Qrq QJ Qac QcQB QcQm QcQC QN Qy7 QQ3 QcJ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YiJM(en s last:S)result parent prev kind child empty:mapped s ->YF s parent ->Ya s(strlit "kind")kind ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcv.finish_body en Yd5 s ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(kind<>n2w 2 ->forall p v,(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->Yw0 v scratchStart(w2n prev)) ->exists p x v o,Yl x=Yl s/\Ya x(strlit "child")child/\
((kind=n2w 2/\((Yj s child 160<>panSem.Word(n2w 0) /\p=YjF) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzs))) \/
(kind<>n2w 2/\x=s/\(p=YjF \/p=Yld))) /\
reached Qcv.finish_body en p x/\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> &Release&_)|(_& -> &_)].
- assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YiJK t last parent prev _(YQ _ _ _ _ Prefix M)Fr Ev Release).
- exact(YiI7 last last parent prev Fr Low Gap(YiI4 last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YhI6 Qcv.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(YiI8 v t last parent prev(YiI7 v t parent prev Fr Low Gap(YiI4 v t parent prev Frame))Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjF \/p=Yld) /\reached Qcv.finish_body en p s/\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjF;split;[now left|];split;assumption.
- exists Yld;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Site&Arm).
exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Site&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj(or_introl eq_refl)_)))))).
exact(YiI8 u t last parent prev(YiJL u t parent prev(YQ _ _ _ _ Pick M)Gap(Range p u Which Arm)Run Fr)Tail).
Qed.
End QcQn.
Module QcQo.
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
Import Qqz Qdb QY Qag QU Qcc QZ Qap QbV QaF Qpj QaP QQ QNY QxF Qrq Qac Qby Q3g QN QQ3 Qa8 Qd3 QIe Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example arms_keep_ev:keeps_key(strlit "ev")Ymw YjF=true/\keeps_key(strlit "ev")Ymw Yld=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YiJN {F}(en:state 64 F)parent prev rec:=buffer_below_rec en parent prev/\
(Yaa(memory en)rec 80=n2w 0 \/w2n(Yaa(memory en)rec 72)+w2n(Yaa(memory en)rec 80)<=w2n(Yaa(memory en)parent 32)).
Lemma YiJO {F}(start x en:state 64 F)child rec parent prev rest:YbS start x ->YaM x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->YH parent ->Yka x en ->YiJN en parent prev rec.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&_&_&upper&Ptr&Buffers)
(A&B&Ch) (_&_&Window)Low Fr(High&_).
pose proof(proj1 Ex)as(E&R&_).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(Yg12 _ _ _ _ _ _ _ Buffers)as(Lo&Size&Fit&Top&_).
destruct Ex as((_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&_&P&_&Le&End) &_).
rewrite P in Ptr;injection Ptr as<-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_&ChildEnd&_);change scratchEnd with 2965299200 in ChildEnd.
change(w2n Yz)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->Yaa(memory en)p i=Yaa(memory x)p i).
{ intros p i H I;unfold Yaa;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YiJN,buffer_below_rec;rewrite !Keep by(auto||lia);split;[lia|exact Window].
Qed.
Lemma YiJP {F}(en s v:state 64 F)parent prev rec p:mapped s ->YH parent ->YF s parent ->YiJN en parent prev rec ->Yl s=Yl(Yfn en parent prev) ->Ya s(strlit "out_start")(Yaa(memory en)rec 72) ->Ya s(strlit "out_size")(Yaa(memory en)rec 80) ->
(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->
(forall i,YmO i ->Yj v parent i=Yj s parent i) ->Yw0 v scratchStart(w2n prev).
Proof.
intros M Fr Act(Below&Window)Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Eq).
assert(Fields:forall i,YmO i ->Yj v parent i=Yj en parent i)by(intros i I;rewrite(Bv i I);unfold Yj;now rewrite Mem).
pose proof(YQ _ _ _ _ Arm M)as Mv.
assert(Ev:YF v parent).
{ unfold YF in*;rewrite<-Act.
destruct Which as[->| ->];[exact(Yar _ _(proj1 active_writer_table)(YjF,s)(proj1 M)(proj1 arms_keep_ev)None v Arm)
|exact(Yar _ _(proj1 active_writer_table)(Yld,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(YlD key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(YfU6 v parent prev(Yaa(memory en)rec 80) (Yaa(memory en)rec 72)Mv Fr Ev(YfU4 en v parent prev Fields Below)).
+unfold Ya;rewrite Words by auto;exact Size.
+unfold Ya;rewrite Words by auto;exact Off.
+destruct Window as[Z|Fit];[now left|right;right].
unfold Yaa;unfold Yj in Fields;rewrite Fields by(unfold YmO;auto);exact Fit.
Qed.
End QcQo.
Module QcQp.
Import SiteTracker.
Import QcQX QcQa Qkk Qaq QkL Qcu QcQe QkW Qjr QcQf Qb5 QNY QcQI Qzh QbzE QfQ QcQl.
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
Import QxY QY QU QUT Qcv Qpz QcZ Qap QbV QaF QQ QxF Qrq Qab QJ Qac QcQB QcQn QcQd QcQo QcQ9 QcQj QcQC QN QQ3.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJQ {F}(en z:state 64 F)child rec parent prev rest bs tx msg fence first:=forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->YaM en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YiM en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcv.finish_body en Ycs sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(Ycs,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->Yj mid msg 32=Yj en msg 32/\
(YiIt en mid child/\
YeT en mid bs tx msg fence first/\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->forall a,YB b len a ->memory mid a=memory en a)) /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Ybg mid child msg) /\
(Yj mid child 160=panSem.Word(n2w 0) ->Yax mid).
Lemma YiJR(en z:S)child rec parent prev rest bs tx msg fence first result empty:mapped en ->YaM en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->YH child ->w2n child+280<=w2n parent ->YiJ3 en parent ->YiJ2 en child parent ->Yiw en parent ->YFQ en parent prev ->Ycu en parent prev ->Y6a en parent prev rest bs tx msg fence first ->YiIQ en bs tx msg fence first ->Ybg en child msg ->
(forall u:S,Yl u=Yl(Yfn en parent prev) ->YiJ7 u bs tx msg fence first) ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YH p/\w2n child+280<=w2n r/\Ycu en p r) ->
(forall mid:S,YeT en mid bs tx msg fence first ->Yax mid ->forall u:S,Yl u=Yl(Yfn mid parent prev) ->YiJ7 u bs tx msg fence first) ->
(forall sn mid,lreach Qcv.finish_body en Ycs sn ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,mid) ->YpU mid child) ->YiJN en parent prev rec ->YiJQ en z child rec parent prev rest bs tx msg fence first ->exists v,(Yj v msg 32=Yj en msg 32/\YiHu en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,YiM en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiJG en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->Yw0 v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJP en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size
Which Done(YiJ5 en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJM en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=YjF \/p=Yld \/p=Yzs)by tauto.
exists v;split.
{ exact(YiJJ en s x v child rec parent prev rest bs tx msg fence first kind message empty p o(path_mapped _ _ _ _ M Path)Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0
ltac:(intro Two;subst kind;destruct Switch as[(Ne&_)|(_&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)];
[exact(False_rect _(Ne eq_refl))|];destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)as(Target& (High&Pass&Park) &Fail&Success);destruct(YiIz en sn mid M F Pre)as(Dom&Grow);pose proof(conj High(YiIv en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid));destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)];
[left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]]
|right;split;[now right|apply(Lookup mid Pass);[apply Success;now rewrite<-E160|exact(eq_trans Eq Sw)]]
|exact(False_rect _(Ne eq_refl))])). }
exact(YiI8 v last z parent prev Tail(YiI7 last z parent prev Fr Low Gap(YiI4 last z parent prev(eq_sym End)))).
Qed.
End QcQp.
Module QcQq.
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
Import Qbg1 Q5v Q7h Qb5 QY QZ Qap QCY Qm3 QaR QN Qaq Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJS(s t:T)child bs tx msg fence first owns:YH child ->YM5 s t child ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\
(forall b len,owns b len ->forall a,YB b len a ->memory t a=memory s a) /\
(Yax s ->Yax t) /\
(Ybg s child msg ->Ybg t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G&D&B&Outside).
pose proof(Y8t _ _ _ Fc Change)as W.
pose proof R as(h&_&_&_&H&Al&Max&_&_&_&Msg&Top&_&_&_&_&_&_&_&Fit).
split;[exact(Yi0 s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a(_&End);destruct(Fit _ _ O)as(_&_&Bound);apply W;lia.
- split.
+refine(YtM s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+assert(Safe:Ygm6 s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(Y8s s t child child Safe Fc(or_introl eq_refl)msg _).
intros i I;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcQq.
Module QcQr.
Import Qb8l Qb5 Qak QY QcKA QaF.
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
Import Qgf Qb4L Qb8j Qb6 Qqz Qar QdY QU Qdz QSK Qayf QxL Qap QbV QkZ QQ Qzt Qac Qb8k QlX QcQA QcQ9 Qkk Qjq QN Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJT(e last:T):witer journal_guard journal_body e last ->last=e \/exists snap count,Ya e(strlit "snap")snap/\
FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(YapI e v Guard Nonzero)|exact Done].
Qed.
Theorem YiJU(start x mid ep en:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YaM x child rec((parent,prev)::rest) ->YuE start x ->Yr3 x bs tx msg fence first ->YH parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->YH p) ->Yax x ->YbO bs tx log bo arr floor ->Yl mid=Yl x ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->Yl en=Yl ep ->
(forall snap count,Yj x child 160<>panSem.Word(n2w 0) ->Yj x rec 24=panSem.Word snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev x p b len ->YFx x tx log b len)) ->Yj en msg 32=Yj x msg 32/\Yax en/\
Yb8 x en bs tx msg fence first/\
(YH child ->Ybg x child msg ->Ybg en child msg) /\
Yka x en/\
pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:Yl en=Yl x ->Yj en msg 32=Yj x msg 32/\Yax en/\
Yb8 x en bs tx msg fence first/\
(YH child ->Ybg x child msg ->Ybg en child msg) /\
Yka x en/\
pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold Yj;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(Ycc x en Eq Links)|].
split;[exact(Ya4 x en _ _ _ _ _ Eq)|].
split;[intros _;exact(Ynw x en child msg(f_equal memory Eq))|].
split;[exact(YmE x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiI0 x en parent prev rest bs tx msg fence first Fr Low(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older(YmE x en Eq)(Ya4 x en _ _ _ _ _ Eq)_).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(classical_dec(Yj x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:YF mid child)by(unfold YF;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:Yj mid child 160=panSem.Word(n2w 0))by(unfold Yj;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(Yi08 mid ep child(proj1 Mm)Act Flag Call);exact Mid. }
destruct(Y9Q mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:Yl e=Yl x)by(now rewrite Fe,Mid).
assert(Ye:Yl en=Yl last)by(now rewrite End,Fl).
destruct(YiJT e last W)as[Eq|(snap&count&S&N&Lt)].
+apply Frame;now rewrite Ye,Eq,Xe.
+unfold Ya in Snap,S;rewrite Snap in S;injection S as<-.
change(eval mid Yea9=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(Yme _ _ _ _(YdC mid _ rec 24 Cur)Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
destruct(YLa e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Ycc x e Xe Links)Bounds(Y8x x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)W)as(_&LastLinks&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj en msg 32=Yj last msg 32).
exact(Yf44 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(Y8x x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)Groups 32 ltac:(lia)). }
split;[exact(Ycc last en Ye LastLinks)|].
split;[exact(YeO x e en _ _ _ _ _(Ya4 x e _ _ _ _ _ Xe)
(YeO e last en _ _ _ _ _ Move(Ya4 last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(Ynw last en child msg(f_equal memory Ye)).
exact(Yf45 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child(Y8x x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)High Groups Fc(Ynw x e child msg(f_equal memory Xe)L)). }
split;[exact(YoD x e en(YmE x e Xe)(YoD e last en High(YmE last en Ye)))|].
refine(YiI1 start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older(YoD x e en(YmE x e Xe)(YoD e last en High(YmE last en Ye)))
(YeO x e en _ _ _ _ _(Ya4 x e _ _ _ _ _ Xe)
(YeO e last en _ _ _ _ _ Move(Ya4 last en _ _ _ _ _ Ye)))_ _).
*apply(Yetd x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,Yo e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold Yo in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound(Qb4L.Yeta x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
*intros p r Old b len Part.
destruct Live as(rn&prior&L&R).
destruct Own as(owns&Rt&Seg).
exact(Yf3z x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False) (ex_intro _ rn(ex_intro _ L R))Rt(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)) (Sep p r Old b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QcQr.
Module QcQs.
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
Import Qgf QbWd Qb4L Qb8j Qb6 Qqz Qbz4 Qar Qb5 QY QU Qdz Qjr QxL Qxq Qap QkZ QQ Qac Qb8k QcQr Qb8l QeN Qkk Qjq QN Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QaR Qaq.
Lemma YiJV(origin x e last y:T)bs pl rows n bo arr tx log buf address msg fence first(frames:list(word 64*word 64)):Yl e=Yl x ->Yl y=Yl last ->YrV x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(exists owns,Y7 x bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->owns b len) ->YIL e last log ->
(forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->YFx x tx log b len) ->forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->forall q,YB b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live(owns&R&Seg)Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(YetL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof(Yf3z x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)L R O(Sep p r I b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len O)as(Base&Size&Roof).
assert(Bound:forall hp,Yo e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yo in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as<-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound(Qb4L.Yeta x e _ _ _ _ Xe G))q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.
Lemma YiJW(origin x y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yax x ->YbO bs tx log bo arr floor ->Ybg x child msg -> (exists owns,Y7 x bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->owns b len) ->
(exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl y=Yl last) ->
(forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->Yl y=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->YFx x tx log b len) ->Yj y msg 32=Yj x msg 32/\Yka x y/\Yb8 x y bs tx msg fence first/\
Ybg y child msg/\(forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->forall q,YB b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res(e&last&Xe&W&Ye)Seed.
destruct(YiJT e last W)as[Same|(snap&count&S&N&Lt)].
- assert(F:Yl y=Yl x)by(now rewrite Ye,Same,Xe).
split;[unfold Yj;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(YmE x y F)(conj(Ya4 x y _ _ _ _ _ F)
(conj(Ynw x y child msg(f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y8x x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YLa e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Ycc x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj y msg 32=Yj last msg 32).
exact(Yf44 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(YoD x e y(YmE x e Xe)(YoD e last y High(YmE last y Ye)))|].
split;[exact(YeO x e y _ _ _ _ _(Ya4 x e _ _ _ _ _ Xe)
(YeO e last y _ _ _ _ _ Move(Ya4 last y _ _ _ _ _ Ye)))|].
split.
+apply(Ynw last y child msg(f_equal memory Ye)).
exact(Yf45 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
Le High Groups Fc(Ynw x e child msg(f_equal memory Xe)Ch)).
+exact(YiJV origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.
Lemma YiJX(x sn y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->YH child ->Yax x ->YbO bs tx log bo arr floor ->Ybg x child msg ->Ycr x bs tx msg fence first frames ->Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Ycs,sn)=(None,y) ->
(forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->Yl y=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yev x p b len ->YFx x tx log b len) ->Yj y msg 32=Yj x msg 32/\Yka x y/\Yb8 x y bs tx msg fence first/\
Ybg y child msg/\(forall p r,List.In(p,r)frames ->YhMG x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgOm sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns&R&Seg).
exact(YiJW x x y child bs pl rows n bo arr tx log buf msg fence first floor frames
M Fc Links Bounds Ch(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye))))Seed).
Qed.
End QcQs.
Module QcQt.
Import Qad QZ Qbg1.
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
Import Qbg1 Q23 Qb8j Q5v Q7h Qb6 Qbz4 Qar Qb5 QY QT QU QN4 Qdz Q7U QBK QUS QxL Qap QaF Qpj QkZ QQ Qac QcQX QcQq QcQs QeN Qkk Qjq QN Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiJY(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yax s ->YbO bs tx log bo arr floor ->Ybg s child msg ->Ycr s bs tx msg fence first frames ->Yl en=Yl s ->evaluate(Yi guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf3W,h)=(None,last) ->Yl t=Yl last ->
(forall u,evaluate(YZq,h)=(None,u) ->evaluate(Yglz,u)=(None,last) ->forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->Yl u=Yl w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yev s p b len ->YFx h tx log b len) ->Yj t msg 32=Yj s msg 32/\YiIt s t child/\Yb8 s t bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->YhMG s t p) /\
Yj t child 160<>panSem.Word(n2w 0) /\Ybg t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch(owns&R&Seg)Pre Run Caught Err Handler End Seed.
destruct(Ygm1 s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJS s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YLq _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YiJW s h u child bs pl rows n bo arr tx log buf msg fence first floor frames
Mh Fr(Lh Links)Bounds(Chh Ch)
(ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(Ygm2 h u Mh Restore)(Seed u Restore Tail))as(Target&High&Move&Child&Park).
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(YlD _ YZq eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygm0 u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YM5 u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct(YiJS u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
split.
{ pose proof R as(hp&_&_&_&_&_&Lim&_&_&_&Room&Top&_).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by(rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yz)with scratchStart in Lim;lia).
unfold Yj in Target|-*;now rewrite(Y8t _ _ _ Fr Change _ Below),Target,(Y8t _ _ _ Fr Fee _ Below). }
split.
- destruct(Ygm8 s h u t child Fee High Change)as(H&K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply YLh;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+intros O Q;exact(proj1(YiJS u t child bs tx msg fence first O Fr Change(Move O(proj1(YiJS s h child bs tx msg fence first O Fr Fee Q))))).
+split.
*intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
*split;[|exact(Ct Child)].
unfold Yj;rewrite(f_equal memory End:memory t=memory last);unfold Yj in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End QcQt.
Module QcQu.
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
Import Qbg1 Qb8j QY Qdz QxL QZ Qap Ql7 Qm3 QN Qas Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJZ(x y:T)child bs pl rows n bo arr tx log address builder msg fence first floor:YH child ->YM5 x y child ->YbO bs tx log bo arr floor ->YrV x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YrV y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first/\
forall b len,YFx x tx log b len ->YFx y tx log b len.
Proof.
intros Fr C(Before&After&Bo&Arr&_)Live.
pose proof C as(G&D&B&_).
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(Y8t _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YeaG x y h h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Live _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)Before ltac:(lia)).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yo in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeaE x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Seg(Lo&Hi);symmetry;apply Keep;pose proof(YP4 y h r c k Ready Seg);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcQu.
Module QcQv.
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
Import QkL Qb8j Qar Qb5 QY QU Qdz Qjr Qcv QxL QcZ Qap QbV QkZ QQ QvL Qac QcQp QcQX QcQs QeN Qkk Qjq QN Qaq SiteTracker Qcu Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJa {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->YaM en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YiM en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcv.finish_body en Ycs sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(Ycs,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
(Yj en child 160=panSem.Word(n2w 0) ->Yj mid msg 32=Yj en msg 32/\
(YiIt en mid child/\
YeT en mid bs tx msg fence first/\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->forall a,YB b len a ->memory mid a=memory en a)) /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Ybg mid child msg) /\
(Yj mid child 160=panSem.Word(n2w 0) ->Yax mid)) /\
(Yj en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->Yl mid=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFx en tx log b len)).
Lemma YiJb(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped en ->YH child ->Yax en ->YbO bs tx log bo arr floor ->Ybg en child msg ->Ycr en bs tx msg fence first((parent,prev)::rest) ->YiJa en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJQ en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(YiJX en sn mid child bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc Links Bounds Ch Res Eq K C NZ Pre(Fail NZ))as(Target& (High&Keys&_) &Move&Child&Park).
split;[exact Target|].
split.
- split.
+split.
*intros a A;apply High;change(w2n Yz)with scratchStart;pose proof(proj1 Fc);lia.
*intros k I;apply Keys;cbn in I|-*;tauto.
+split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite<-Z;unfold Yj;symmetry;apply High.
change(w2n Yz)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End QcQv.
Module QcQw.
Import Qkq QwA Qwy Qaz.
Import SourceSemantics Parameters.
Import QcQZ QG Qan QaI.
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
Import Qbg1 Qbg2 Qbg3 Q23 Qb8j Qar Qb5 QY QT QU QN4 Qdz QBK Qjr Qcv QxL QcZ Qap QbV QkZ QQ QJ Qac QcQp QcQt QcQY QcQu QcQv QeN Qkk Qjq QN SiteTracker Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiJc {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcv.finish_body,en)=(Some result,z) ->YaM en child rec((parent,prev)::rest) ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->YiM en rec parent prev(n2w 2)message ->forall sn mid,lreach Qcv.finish_body en Ycs sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(Ycs,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
(Yj en child 160=panSem.Word(n2w 0) ->
(forall d done err h last,reached Qcv.finish_body en(Yi guestFn_create_finish)d ->Ya d(strlit "child")child ->Ya d(strlit "msg")message ->Yl d=Yl en ->evaluate(Yi guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->reached Qcv.finish_body en Yf3W h ->Yl h=Yl done ->Ya h(strlit "err")err ->evaluate(Yf3W,h)=(None,last) ->Yl mid=Yl last ->forall u,evaluate(YZq,h)=(None,u) ->evaluate(Yglz,u)=(None,last) ->forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->Yl u=Yl w ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFx en tx log b len)) /\
(Yj en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->Yl mid=Yl last ->Ya e(strlit "snap")snap ->FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFx en tx log b len)).
Lemma YiJd(start en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->reached QG.entry_call start Qcv.finish_body en ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->Yao en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiIn start(clock z) ->YiIj start ->w2n(YE bs)+59<=w2n tx ->Ybt en log ->mapped en ->YH child ->Yax en ->YbO bs tx log bo arr floor ->Ybg en child msg ->Ycr en bs tx msg fence first((parent,prev)::rest) ->Yi0J bs tx msg fence first en child rec ->YiJc en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiJQ en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(YiJb en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YgmA Qcv.finish_body en sn mid child message(Yac _ _ _ _ Path)
(proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(YiIx en mid child message bs tx msg fence first((parent,prev)::rest)M(proj1 Chain)Fc Res Links Ret(YiIy start en mid z _ child message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _
Ms Base Low HitEn Run Get Clear Gap Names(ex_intro _ floor Bounds)Fc Cursor Rt Res(Keys(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))))as(Target&H&Pass&Park&Flag&L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _(NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(Ygm1 en d done h child err M(proj1 Chain)F Body Caught)as(_&Fee).
assert(Keep:forall u,evaluate(YZq,h)=(None,u) ->evaluate(Yglz,u)=(None,last) ->forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->Yl u=Yl w ->Ya e(strlit "snap")snap ->FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrV h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFx h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address&Live) &Sep).
destruct(YiJZ en h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fc Fee Bounds Live)as(L&Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(YiJY en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Fc(proj1 Chain)Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)as(Target&H&Pass&Park&NZ&Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _(NZ E))).
Qed.
End QcQw.
Module QcQx.
Import QyK QcP9 Qlp Qdb QwA Qwy.
Import Qu5 SiteTracker Qjr QkW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr Qdb QY QdY Qgq Qcv Qiq Qde QcW FrameIterationWork Qba Qap QfQ QbV QaF QaP QcM QaU QaX Qbx Qa1 QaK Qcg Qzt Qai Qce QJ Qac QpG QlX QcQd QcQ7 QcQ9 QHx Qaa QN QG QIe Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Definition YiJe {F}(start x y:state 64 F):=forall child rec parent prev,YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(YfX,Ya0(dec_clock x))=(None,mid) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached YU(dec_clock x)Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->clock y<=clock z ->YF en child ->reached QG.entry_call start Qcv.finish_body en/\YiJ2 en child parent/\
forall sn post,lreach Qcv.finish_body en Ycs sn ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,post) ->YpU post child.
Lemma YiJf input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->YbS start x ->YbP(dec_clock x)y j ->YiJe start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start Yb7 x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(Yn _ _ _ _ _ _ Iter Visit)as Hit.
assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(YYU input ctxt s0 k(cut+1)head x ep en D Layout Late H Pre On Iter Route Edge)as(_&Keys).
destruct Bx as(kid&rec&tail&root&stack&Ex&Rest).
destruct Ex as(_&_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as<-.
unfold YF in Act1,Act;rewrite Act in Act1;injection Act1 as<-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(YiEv input ctxt s0 k(cut+1)en z result c D r Layout CurEn Rlo ltac:(lia)U P Hit Body(N.le_trans _ _ _ Low Time)Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(YiEn input ctxt s0 k(cut+1)en c D Layout ltac:(lia)Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow(N.le_trans _ _ _ Low Time))). }
Qed.
End QcQx.
Module Q7p.
Import Qlp QcQx QwA Qwy.
Import Qu5 SiteTracker Qjr QkW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfr Qdb QY QdY Qgq Qcv Qiq Qde QcW FrameIterationWork Qba Qap QfQ QbV QaF QaP QcM QaU QaX Qbx Qa1 QaK Qcg Qzt Qai Qce QJ Qac QpG QlX QcQd QcQ7 QcQ9 QHx Qaa QN QG QIe Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Definition YiJg {F}(start x y:state 64 F)bs tx msg fence first:=forall child rec parent prev rest,YaM x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya5 y parent prev ->Yd1 x y parent prev ->Ycu x parent prev ->Yj y msg 32=Yj x msg 32/\YiHu x y child parent prev rest bs tx msg fence first.
Definition YiJh {F}(x:state 64 F):=forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).
Definition YiJi {F}(start x y:state 64 F):=forall child rec parent prev,YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YH child ->forall mid ep en r z,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(YfX,Ya0(dec_clock x))=(None,mid) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->follows_route Ywd YU(dec_clock x)Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run Yl8(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->reached YU(dec_clock x)Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->clock y<=clock z ->YF en child ->reached QG.entry_call start Qcv.finish_body en/\YiJ2 en child parent/\
forall sn post,lreach Qcv.finish_body en Ycs sn ->Yl sn=Yl en ->evaluate(Ycs,sn)=(None,post) ->YpU post child.
Definition YiJj(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->YbP(dec_clock x)y j ->YuE start x ->Ysk x msg ->Yr3 x bs tx msg fence first ->Yui x ->
(YiIn start(clock y) ->YiIj start ->YiJh x ->YiJi start x y ->YiJg start x y bs tx msg fence first) ->Yj y msg 32=Yj x msg 32/\YuE start y/\Ysk y msg/\Yr3 y bs tx msg fence first/\Yui y.
Lemma YiJk input ctxt s0 k cut head bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->YvU start cut ->reached QG.entry_call start driver head ->
(forall x,Qbx.driver_prefix head x ->cut+1<=clock x ->Y8 x) ->YiJj start head(cut+1)bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(YiHs input ctxt s0 k cut head bs tx msg fence first x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJf input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiIo input ctxt s0 k(cut+1) (clock y)D U P Low) (YiIk input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)|
(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiHw x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiHx x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Q7p.
Module QcQy.
Import QcQC.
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
Import Qb6 QbzJ Q45 QO6 Qap QfQ QbV QRV QlX QcQB QcQ9 Qkk QN Qaq Qb9k Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiJl(x u z y:T)parent prev rest hp:YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ycu u parent prev ->Yo u hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart) ->YSH x u z parent rest ->pop_tail z y parent prev ->YSH x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit(D&G&W&Park)(E&Grow&Heap&_).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _(W q Q)).
destruct(YyH u parent prev hp q(YeM u parent prev Full)Fr Ptr Q)as[H|H].
+apply Heap;left;lia.
+apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _(Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold YB in Cell;lia.
Qed.
Theorem YiJm(x z y:T)child rec parent prev rest bs tx msg fence first:YaM x child rec((parent,prev)::rest) ->Yr3 x bs tx msg fence first ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ycu x parent prev ->pop_tail z y parent prev ->YiHu x z child parent prev rest bs tx msg fence first ->YiHu x y child parent prev rest bs tx msg fence first.
Proof.
intros C(owns&R&Seg)Fr Gap Low Room Before Effect Paths.
destruct R as(hp&_&_&_&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len(Seg child rec _ C p r(or_intror(or_intror Old))b len(or_introl Part)))as(_&_&Roof);lia. }
pose proof Effect as(_&_&_&Pass).
destruct Paths as[(Span&Move)|(u&v&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&First&Last&Move&End)].
- left;split;[exact(YiJl x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more&Ru&Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru)Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move(YeO v z y _ _ _ _ _ End(Pass bs tx msg fence first))))))))).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Lim&_).
destruct(Yf8Q u v h M H Al Lim Call)as(k&P&_&_&Hi).
destruct First as(D&G&W&_).
pose proof(Yns x u parent prev Before D G W)as Full.
pose proof(YhMl u v parent prev h child M Fr Gap(proj1(proj1 I))Ch H Lim Al Full Call)as Returned.
exact(YiJl x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End QcQy.
Module QcQz.
Import Q5k QSK Qkq Qhe QZ QwA Qwy Qan QcQw QcQX Qfo QcQf Qh8 Qaz QaA QcQI QHx QkF QuG QcQA Qzh QbzE QbzF Qad QvL Qa8 Qqz.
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
Import QxY Qbrc Qb8j Qbwk Qdb Qar QY Qhr QjT QdY Qdz Qgq Qfa Qcv Qiq QxL Qde QiD QcW FrameIterationWork Qba Qap QfQ QbV QaF QaU QkZ QaX Qa1 QQ QbO Qcg Qab Qzt Qce QJ Qac QlX QcQp QcQB QcQr QcQd QcQo Q7p QcQy QcQC Qkk QN Qa8 QoS Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiJn {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaM x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya5 y parent prev ->Yd1 x y parent prev ->Ycu x parent prev ->forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->YRi x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first.
Theorem YiJo(start x y:T)j bs pl rows n bo arr tx log buf msg fence first floor:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->Ybt x log ->mapped x ->YbS start x ->YuE start x ->Yr3 x bs tx msg fence first ->Ysk x msg ->Yl3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YE bs)+59<=w2n tx ->Yax x ->YbO bs tx log bo arr floor ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->Ynz bs tx msg fence first x ->YiJn x y bs pl rows n bo arr tx log buf msg fence first ->YiIn start(clock y) ->YiIj start ->YiJh x ->YiJi start x y ->YiJg start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support
child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:YlV y)by(destruct(YeL y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg9w(dec_clock x)y j(proj1 M)Run Act Step)as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcv.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\
(Yl y=Yl z \/exists h u,Yl h=Yl z/\evaluate(YwS,h)=(None,u) /\Yl y=Yl u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(YlG _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaN _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaN _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(YlG _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJU start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YF in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y6a en parent prev rest bs tx msg fence first).
{ refine(YiIR x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiIQ en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Yns x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfG5 start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcNO x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yz)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:Yiw en parent).
{ unfold Yiw,Ybj in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YFQ en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhMc x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh8U start x en child rec _ Bank Chain(YcE _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(YQ _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya5 u parent prev)by(change(Ya5(Yl u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhIc h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent/\Yj x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaN _ _ _ N)))as Fc.
assert(Finish:Yaf(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiIn start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiJ4 start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJO start x en child rec parent prev rest Bank Chain(Saved parent rec B Parent)(YcE _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi0J bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcE _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaN _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply(proj1 High);change(w2n Yz)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yq by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Yca x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite(proj1 High);[exact Cell|change(w2n Yz)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YRi en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi1s x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(Y9Q mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiJT e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yl en=Yl x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiJc en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(YiJR en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn(ChildEn Fc Child0) (fun u=>YiJ8 en u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RtEn LinksEn Addr)
(YiIw x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)ltac:(intros post Pass L u Sw;destruct(Pass(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RtEn)as(more&Ru&Sub);exact(YiJ8 post u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yej post bs tx msg fence first _ more Ru Sub)L Addr Sw))Restore Output(YiJd start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr(YlU YU(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths))as(v& (TargetV&Short) &Tail).
assert(Total:pop_tail v y parent prev).
{ refine(YiI8 v z y parent prev Tail _).
refine(YiI7 z y parent prev Fr ltac:(lia)Room _).
exact(YiI6 z y parent prev Mz Fr ltac:(lia)Room St Exit). }
split.
{ rewrite<-TargetEn,<-TargetV;unfold Yj;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h&_&_&_&_&_&Lim&_&_&_&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
refine(YiJm x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia)Room Before
Total(YiHz x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End QcQz.
Module QcR0.
Import Qc0M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QSf QkL Qc19 Qc1A QbVu QbvB Qb6 Qbvd Qdb QY Qgq Qh5 QaJ FrameIterationWork QbZ QfQ QbV QaF QbEP QjX Qta QQ QbO Qje Qs5 Qzt QpG QXS Qkk QN Qaq Qa8 Qi1 Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YiJp {F}(s t:state 64 F)ev rec tail:=
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->forall x,YB b len x ->memory t x=memory s x) /\
(exists l,YCH t ev rec l/\Yj t ev 88=panSem.Word l).
Lemma YiJq(s:S)frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r]rest IH];[exact(fun _=>Logic.I)|].
intros(_&O&Sep);exact(conj(IH O)Sep).
Qed.
Theorem YiJr(start x u:S)lower root stack ev rec tail pc bs tx msg fence first:let a:=Ybk(Ya0(dec_clock x))pc in
let y:=YjN(dec_clock x)u pc in
mapped x ->Y8 x ->evaluate(YA,a)=(None,u) ->YaM x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yvp start x bs tx msg fence first ->YeT a u bs tx msg fence first ->
(qbb a ev rec u \/YUX start a a u ev rec tail lower) ->YbS start y ->Yui y ->
(forall p,Yed a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~YF u ev ->~YHF u) ->YiJp x y ev rec tail ->YuE start y.
Proof.
intros a y M(hp&fp&sp& (Hp&_) &_)Call C N((Bank&X) &Res)Pass Route Next Ord Hot Empty(Heap&Parent).
destruct(X ev rec tail C)as((l&Inv) &Park).
assert(Obs:Yd1 x y ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
pose proof(YpA x y ev rec _ _(proj2(proj2 C))
(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(Move:YeT x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns(Ya4 x a bs tx msg fence first eq_refl owns R))as(more&T&Sub).
exists more;exact(conj(Ya4 u y bs tx msg fence first eq_refl more T)Sub). }
destruct(YhPw x y root stack ev rec tail l bs tx msg fence first hp(proj1(evaluate_invariants _ _ _ _ Call)) (YhPv a u M Call)N Hp Inv(Res ev rec tail C)Move Heap Park Obs Hot)as((Fp&Tl&Sep) &Away&Held).
pose proof(Yg13 _ _ Next)as B.
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&Capture&child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(lp&Place&Slot).
exact(proj1(YfYp start y ev rec tail lp bs tx msg fence first B(conj Et(conj Ct Sp))Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~YF u ev).
{ unfold YF in Et|-*;intro E;rewrite Et in E;injection E as<-.
destruct(YaN _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Capture Diff fresh Ct)as(_&_&Ready).
destruct(YhOY y child fresh(YQ _ _ _ _ Call M)
(YhOZ u y child fresh eq_refl(Ready child Et)))as(Full&lc&Place&Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaM y child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(YfAT y ev rec tail Fp Tl)as All.
refine(proj1(YfYp start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All(YhGY y child fresh _(YiJq y _(Ord _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Away)))).
destruct Held as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
+injection Pair as<- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+exact(Kept p r I b len Rel).
Qed.
Lemma YiJs(start a u:S)ev rec tail lower:mapped u ->(qbb a ev rec u \/YUX start a a u ev rec tail lower) ->
~YF u ev ->~YHF u.
Proof.
intros M[(((Act&_) &_) &_)|(_&_&Capture&child&fresh&kind&msg&Act&Cur&_)]Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_&_&Ready).
destruct(Ready child Act)as(_&_&Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End QcR0.
Module QcR1.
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
Import QbrE Qbve QY QT QU Qe5 Qfa Qes QaJ QZ QbD Qap QfQ QbV QaF Qf1 QQ Qbk Qs5 QwS QaE Q5S QJ Qac QcR0 QlX Qa9Q Qkk Qil QN QGf Qat Qgx Qae Qad Qa5.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YZK {F}(a z:state 64 F)ev rec tail:=YiJp a z ev rec tail/\
(forall p,Yed a ev p ->scratchStart<=w2n p ->memory z p=memory a p).
Definition Y7O {F} op main(start a:state 64 F)ev rec tail:=
(forall h y r,reached main start(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(panSem.Return r),y) ->YZK a y ev rec tail) /\
(forall h y exn,reached main start(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh y/\YZK a y ev rec tail).
Theorem YiJt op main(start a out:S)ev rec tail hp:Yuh a ev rec tail ->Yo a hp ->scratchStart<=w2n rec ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev a p b len ->w2n b+len<=scratchStart) ->List.In op[240;241;242;244;245;250] ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Y7O op main start a ev rec tail ->evaluate(YA,a)=(None,out) ->YZK a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap(Success&Failed)Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YzH main start en z op _ _ rv(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YZK a(Yl z)ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YzG main start en z op _ _ exn(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YF(Yl z)ev/\
FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\
Ybh(Yl z) /\YZK a(Yl z)ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez&Cz&Bz& (Heap&l&Pl&Slot) &Keep).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnS entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(YZK a(Yl out)ev rec tail).
rewrite End;split.
+split.
*intros p r I b len D q Inside.
change(memory u q=memory a q);rewrite<-(Heap p r I b len D q Inside).
apply Words;destruct Inside as(_&Inside);specialize(Bounds p r I b len D).
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
split.
-- intros i OffsetIn Alias;subst q;cbn[List.In]in OffsetIn;rewrite Yq in Inside by(change(dimword 64)with 18446744073709551616;intuition lia);lia.
-- intro Alias;subst q;rewrite Yq in Inside by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(YhGZ u ev rec).
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Yds in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(YfAp a ev rec hp p(YeM a ev rec(proj1 Pack))Fe Hp Low Own).
Qed.
Lemma YiJu op main(start a u:S)ev rec tail l bs tx msg fence first:YaM a ev rec tail ->xinv ev rec tail l a ->Yr3 a bs tx msg fence first ->List.In op[240;241;242;244;245;250] ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Y7O op main start a ev rec tail ->evaluate(YA,a)=(None,u) ->YZK a u ev rec tail.
Proof.
intros C(Exec&Pack&_) (owns&R&Seg)Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp&_&_&_&H&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
refine(YiJt op main start a u ev rec tail hp Pack H(YcE a ev rec Exec)_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n Yz)with scratchStart in Limit.
exact(N.le_trans _ _ _(proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D)))))Limit).
Qed.
End QcR1.
Module QcR2.
Import QcO0 QcNw Qzh QcLY QcNz Qbvu Qkh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb5 QT Q8d Qb0 QaJ Qap QbU Qf1 QbK Qaj QcMC QVD Qrs QpP QQ QjI Qab Qai Qao QJ Qbu Qac Qah QcR1 Qk7 Qaa QaI QN QG Qd3 QEs QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YiJv {F} op(a:state 64 F)ev rec tail:=forall h y result,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->YZK a y ev rec tail.
Lemma YiJw tail input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->
((forall e pre,reached YA a(Yi(YaA op))e ->Yl e=Yl a ->evaluate(YdM(Yi(YaA op)),e)=(None,pre) ->Yiw pre ev) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->forall site name args,Ydx Yh4 name=true ->name<>strlit "extend_memory" ->YN site name args ->YcF(YdM(Yi(YaA op)))h(rjbL h ev rec)site name args) ->YiJv op a ev rec tail) ->Y7O op YA a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6e input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBa input ctxt s0 k lower a u e e ev rec Yhd(Yi f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiBy input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiC0 _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:YiJv op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At(Yn _ _ _ _ _ _ Site At)Eq). }
intros e pre Rl Feq Pre.
set(f0:=YaA op)in*.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Feq);split;[exact(conj(Yep a e ev rec MG Ex)(fun q _=>eq_refl))|];split;[exact(Yem a e ev MG Pb)|];unfold Y8,YaK in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(YiBt e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter InnerBody Fl.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YFA start x z e site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(YhH6 start x z site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
assert(MG:Yy h=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaK in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(Yfz6 start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(WWcb h _ Kind At Root Eq)(Yep a h ev rec MG Ex)
(Yem a h ev MG Pb)Ah Run)as((((V&C&E&_) &_) &_) &_).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcR2.
Module QcR3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QCV Qbvq QbY7 QT Qd2 Qes QaJ Qap Qf1 Qgv Qbn QbS QbO Qbk Qai QJ Qac QcR2 Qk7 Qzh Qkk Qaa QN Qaq QG Qau.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Definition YN3 {F}(s pre:state 64 F)ev:=forall rec a,YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->YeF ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).
 
Lemma YiJx(s pre:S)ev:YN3 s pre ev ->YC3 s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
Proof.
intros Keep.
assert(Diff:~(w2n ev+80<=w2n ev))by lia.
split.
- intros rec a Fr Gap Cl Hand Cell;split;[|exact(Keep rec a Fr Gap Cl Hand Cell)].
intros owns(_&_&_&_&_&_&_&Bad&_);contradiction.
- split.
+intros L(_& (_&_&_&_&_& (_&_&_&_&_&_&_&Bad&_) &_) &_);contradiction.
+intros ws item kb(_&_&_&_&_&_&_& (_&_&_&Bad&_) &_);contradiction.
Qed.
Definition YiJy {F} op(a:state 64 F)ev(rec:word 64)tail:=let body:=Yi(YaA op)in(forall h,reached YA a body h ->Yl h=Yl a ->forall pre rr,evaluate(YdM body,h)=(rr,pre) ->YaX rr ->YN3 a pre ev) /\
(forall h y r,reached YA a body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yev a p b len ->forall x,YB b len x ->memory y x=memory a x).
Lemma YiJz input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->
(forall e pre,reached YA a(Yi(YaA op))e ->Yl e=Yl a ->evaluate(YdM(Yi(YaA op)),e)=(None,pre) ->Yiw pre ev) ->YiJy op a ev rec tail ->YiJv op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room(Prefix&Heap)h y r At Eq Eval Flow.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(YhGy input ctxt s0 k lower a h y(YaA op)r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(Yn _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le)Kind Nest X Hp Hi(fun pre rr E L=>YiJx a pre ev(Prefix h At Eq pre rr E L))
(fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QcR3.
Module QcR4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbvo QKS QbY4 Qbvp Qes QbO Qbk QcR1 QcR3 QeN QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiK0(s t:S)ev rec root stack tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y8 s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YN3 s t ev ->Yk6 s t bs tx msg fence first(fun _ _=>True) ->YZK s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
pose proof(YiJx s t ev Cells)as Pre.
destruct(YhGt s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre(YYE t ev))as(Keep&_).
pose proof(YhGw s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre(YYE t ev))as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End QcR4.
Module QcR5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QSa QKS Qb6 Qsq Qan Qmj Qd6 QaI QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiK1 sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->Yao x bs pl rows n bo arr tx log builder msg fence first ->Yk6 x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
pose proof(YZM x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yc3 x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YB in Cell;lia.
Qed.
End QcR5.
Module QcR6.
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
Import QkL Qbcb QCV QSa QbcI QKS QbcH QbcD QIy QcM6 Qsq Qan Qap QbK QgB Qcd QakO Qmj Qd6 QQ Qab QcR5 QN Qae Qau Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiK2 sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:w2n YG<=w2n bs ->fresh_output x z hp stop ->YdR x bs pl rows n bo arr tx log builder msg fence first ->YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yk6 x z bs tx msg fence first sel.
Proof.
intros Floor Out(RM&Cache&Idx).
split;[|exact(YiK1 sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(YqZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(YdgN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
Qed.
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiK3 builder(x:S):=
(((YkD e x ev ev ev ev ev ev rec watch/\
(YdR x bs pl rows n bo arr tx log builder msg fence first/\
Yk6 e x bs tx msg fence first sel)) /\
Yad x ev/\Y8 x) /\record_words e x rec).
Lemma YiK4 builder second early:w2n rec<=w2n watch ->mapped e ->Yb5 e Yc9 Yc8 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_cut early second)e(YiK3 builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as((((_&Cell) &Ix&Pack) &Buf&Ga) &Words).
destruct(Ygav x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
destruct(YiK2 sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz&Step).
assert(Empty:QkL.YeT e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(Yim e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck e en second _ M Layout(Ygbl early second e en f args Visit))as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbx x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End QcR6.
