From Candidate Require Import ProofBatch0057 ProofBatch0006 ProofBatch0000 ProofBatch0058 ProofBatch0122 ProofBatch0121 ProofBatch0067 ProofBatch0014 ProofBatch0002 ProofBatch0007 ProofBatch0022 ProofBatch0092 ProofBatch0089 ProofBatch0046 ProofBatch0039 ProofBatch0025 ProofBatch0035 ProofBatch0018 ProofBatch0054 ProofBatch0081 ProofBatch0123 ProofBatch0003 ProofBatch0120 ProofBatch0024 ProofBatch0001 ProofBatch0045 ProofBatch0004 ProofBatch0062 ProofBatch0013 ProofBatch0023 ProofBatch0080 ProofBatch0040 ProofBatch0047 ProofBatch0103 ProofBatch0096 ProofBatch0063 ProofBatch0036 ProofBatch0011 ProofBatch0098 ProofBatch0070 ProofBatch0085 ProofBatch0097 ProofBatch0084 ProofBatch0056 ProofBatch0111 ProofBatch0114 ProofBatch0101 ProofBatch0034 ProofBatch0055 ProofBatch0100 ProofBatch0083 ProofBatch0086 ProofBatch0090 ProofBatch0021 ProofBatch0059 ProofBatch0012 ProofBatch0091 ProofBatch0069 ProofBatch0051 ProofBatch0094 ProofBatch0077 ProofBatch0076 ProofBatch0072 ProofBatch0053 ProofBatch0073 ProofBatch0082 ProofBatch0074 ProofBatch0052 ProofBatch0095 ProofBatch0093 ProofBatch0118 ProofBatch0010 ProofBatch0064 ProofBatch0066 ProofBatch0110 ProofBatch0108 ProofBatch0065 ProofBatch0044 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0107 ProofBatch0106 ProofBatch0102 ProofBatch0060 ProofBatch0043 ProofBatch0041 ProofBatch0037 ProofBatch0005 ProofBatch0099 ProofBatch0071 ProofBatch0109 ProofBatch0032 ProofBatch0078 ProofBatch0088 ProofBatch0038 ProofBatch0029 ProofBatch0049 ProofBatch0026 ProofBatch0068 ProofBatch0028 ProofBatch0075 ProofBatch0020 ProofBatch0009 ProofBatch0019 ProofBatch0104.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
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
Import Qb8 QY QT Qpa Q8U QPy Qb3 QaJ QZ Qap QbU QVe Qrk QRo Qsz QQ QjE Qai Qao QJ Qbw Qac Qk5 QaI QN QG QAh QEw QiE QcNu Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiFL input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yh5 op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->YrD(Yob op)z P) ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(Yi3N e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At(Ix&Ptr)Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(Yi6T a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(YdK(Yh f0))e site x1 ->
QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->Yfza rec(set_locals ls1(dec_clock x1)))
by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+exact(YgBT input ctxt s0 k lower a u e e ev rec Yg6(Yh f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+rewrite<-Ptr;unfold Yj.
apply(YiBn _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yi6R input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz&Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End QcPG.

Module QcPH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb8 QY QT Qpa Q8U QPy Qb3 QaJ QZ Qap QbU QVe Qrk QRo Qsz QQ QjE Qai Qao QJ Qbw Qac Qk5 QaI QN QG QAh QEw QiE QcNu Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QpW QaU QcOF QS8 QaR QcPF QcPG QcP6 Qab QbM Qaj QcNL QcM6 QbT Qbm Qd8 Qaa.

Definition YiFM {F}(a:state 64 F)ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached YA a(Yh f0)e ->Yl e=Yl a ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
forall x p ls rt r z,reached(YdK(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yj z msg 32=Yj x msg 32.

Lemma YiFN base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
((base=ev/\off=112) \/
(base=msg/\off=32/\Yhyu a msg/\
(exists owns,Y7 a bs tx msg fence first owns) /\YiFM a ev rec msg)) ->
Yj u base off=Yj a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6S input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBT input ctxt s0 k lower a u e e ev rec Yg6(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:YQD ev base off).
{ destruct Mode as[Ptr|(-> & -> &Root&_)];[left;exact Ptr|right;exact(Yhyw a msg Root)]. }
refine(YiFK base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> &_&_&Writer)].
2:{ intros x p ls rt r z At(Ix&Slot)Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(YiFL input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiEz base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(YiAH input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Run))Run)
as(child&cr&cm&_&_&_&_&_&_&_&RootKeep&Parent&_).
destruct Mode as[(-> & ->)|(-> & -> &_& (owns&R) &_)].
- exact Parent.
- exact(RootKeep Quiet a(proj1 Ma)Site Path bs tx msg fence first owns R).
Qed.

Lemma YiFO input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(YiFN ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2(or_introl(conj eq_refl eq_refl))).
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
Import QbRK Qb8 QY QT Qpa QU Q8U QPy QcLn Qb3 QcA QaJ QZ Qap QaF QaU Qsz Qk3 QQ QjE QbRJ Qab Qbn Qao QJ Qac Qb9 Qk5 QaI Qmc QN Qaq Qas QAh Qam QEw QbmE QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma YiFP {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v:
mapped y ->YF y ev ->YH ev ->
YjM y bs pl rows n bo arr tx log builder msg fence first ev ->
Ya y(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,y)=(Some(panSem.Return v),z) ->
Yj z msg 32=Yj y msg 32.
Proof.
intros Mx Act Fr(a&b&RM& (fl&Rows) &Links)Key Run.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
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
pose proof(Ya7 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low&Span&Top).
assert(Away:Yav(fun c len=>c=fence/\len=w2n first-w2n fence)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygye y z ev hp a addr v fence(w2n first-w2n fence)Mx Act
(conj(Ycf y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
Low Span Top(proj1(Yfg _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem YiFQ(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yh5 op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->
YrD(Yob op)z P) ->
forall site x args p ls rt,reached(YdK(Yh f0))e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(Yi6T s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)
as(_&_&_&addr&_&_&_&_&_&Addr&_).
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi57 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YnL x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_&_& (Ev&_) &_&Root).
exact(YiFP(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Import QbM Qd8 QpW Qrk QcPH Qai QG Qaj QbT QcM6 Qaa.
Definition YiFR {F}(a:state 64 F)ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached YA a(Yh f0)e ->Yl e=Yl a ->
forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->
forall x p ls rt r z,reached(YdK(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yj z msg 32=Yj x msg 32.

Lemma YiFS input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
YiFR a ev rec msg ->YiFM a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args(YQq f Wm Ne Nw)Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFQ a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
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
Import Qxg QbRK Qb8 QY QT Qpa QPy Qb3 QaJ Qap QbU QAX Qf5 Qaj QaU Qrk Qsz QQ QjE QbRJ Qab Q0U QcM8 QcM7 Qai Qao QJ Qac Qag QcOw QcPA QcPI Qaa QaI QN QG QAh Qam QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem YiFT(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrD(YeA op)e P ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTE op Op)as(Cut&Only&Scan&_).
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrD(YKB op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6f op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6h op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
destruct(Yi6k s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)
as(_&_&_&addr&_&_&_&_&_&Addr&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YnL x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_&_& (Ev&_) &_&Root).
exact(YiFP(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Definition YiFU {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
YiEF h op ev rec root 32 site f args.
Lemma YiFV input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
YiFU a op ev rec msg ->YiF8 a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))as Me.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor&Order&Ix&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFT a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPJ.

Module QcPK.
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
Import Q6e QEs QQ QJ QN Qad Qav.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

 
Lemma YiFW {F}(s t:state 64 F)ret q:
mapped s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Y8 z/\(exists hp,Yo z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q) ->
memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y8 z/\(exists hp,Yo z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(Y1A s t ret P M Run _(fun x H=>proj1 H)_ Code))).
- intros x y G _ _ H;unfold P,Y8,YaL,Yo in*.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y(hp&stop& [H T Al[Lo Hi]_ _ _ _ Keep] &Keys&_)
((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) & (v&V&Fit) &Eq).
unfold Yo in H,V;rewrite H in Ptr,V;injection Ptr as<-;injection V as<-.
split.
+exists stop,fp,sp;split.
*unfold YaL;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
Qed.
End QcPK.

Module QcPL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcL Qb8 QY QT Qpa QU Qkd QEs Qax Qb3 QaJ QZ Qap QAX QbM Qaj QgL QcLl QcM6 QaU Qrk QcLA Q9h QpW Qsz QQ QbT Qab Qai QbEz Qao QJ Qac Qag Qba0 QcPK QcPI Qk5 Qaa QaI QN QG QAh Qam QEw QPu QiE Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QbU QjE Qbr QxQ Qf5 QbcO Q0U QcPJ QcOw.
Lemma YiFX mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\Yh5 op=f0/\mark=Yg6) \/
((op=241 \/op=242) /\Yaz op=f0/\mark=YbX)) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->
YN site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.


assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(YaG(Yi3V op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3V op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Ylg x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
Ya x(YgJ op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(Ygc7 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgcN op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi3J en z ex(proj1 Mx)Run). }
refine(YiFW en z rv(msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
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
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in*.
pose proof(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(YgWS input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body)as(Keep&_).
pose proof(Yi52 input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnL x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)
as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.

Definition YiFY {F}(a:state 64 F)ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached YA a(Yh f0)e ->Yl e=Yl a ->
forall site args,YN site(strlit "ext_code_of")args ->
forall x p ls rt r z,reached(YdK(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yj z msg 32=Yj x msg 32.

Lemma YiFZ input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
YiFY a ev rec msg ->YiFR a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFX Yg6 input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low(or_introl(conj Op2(conj Lf eq_refl)))Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.

Definition YiFa {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->YN site f args ->
YiEF h op ev rec root 32 site f args.
Lemma YiFb input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
YiFa a op ev rec msg ->YiFU a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFX YbX input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low(or_intror(conj Op(conj eq_refl eq_refl)))Me En Fr Gap Ex Arena Layout Links W1 W2
site x args p ls rt r z At Here Invo Run Flow).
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
Import Qb8 QT Qnk Q8U Qb3 QaJ Qap QAX QbM Qaj QcM6 Qrk Qsz QQ Qab Qai QJ Qac Qag Qba0 QcPL Qk5 Qaa QaI QN QG Qam QEw QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QY QRP QaU QVp Q0U QcOw Qf5 QxQ Qxg QbU QjE Qao QpW.
Lemma YiFc input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(YgWR input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma YiFd input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
YiFY a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2
e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf);subst f0.
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YrZ a u e x z Yg6 _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFc input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(Y9m input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first
site(strlit "ext_code_of")args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.

Definition YiFe {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->
YiEF h op ev rec root 32 site f args.
Lemma YiFf input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
YiFe a op ev rec msg ->YiFa a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YrZ a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFc input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(Y2S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first
site(strlit "ext_code_of")args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
End QcPM.

Module QcPN.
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
Import Qjl Qc1F Qc7q QKx QHK QbhE QT QU Qan QgL QbT QwZ Qai QJ Qgr QcOc Qnx Qaa Qbj QaI QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiFg sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,YiDh s bs tx key ->Ya s(strlit "addr")key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
YkX s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yd5 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoN s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(YfZ s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YhQ3 sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time(proj1 Ix)Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t/\YkX s t bs tx msg fence first sel).
{ refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(fun u=>G u/\YkX s u bs tx msg fence first sel)
D Visit(reached_root _ _)(conj(proj1 Ix)(Yof s s _ _ _ _ _ sel eq_refl))_ _ _ _ Run).
- intros u v E(R&A);split.
+exact(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+exact(Yib s u v _ _ _ _ _ sel A(Yof u v _ _ _ _ _ sel E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A)Fr;split.
+exact(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+refine(Yib s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(Yti u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
apply Keep;unfold YB in Cell;lia.
- intros en last v At Fr Ad(R&A)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(YnC s en tx 8 20 key Fr TxKey)as Ty.
pose proof(YnC s en bs 72 20 key Fr BlockKey)as By.
split.
+exact(proj1(Ygp5 input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)).
+exact(Yib s en last _ _ _ _ _ sel A
(YhaH sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)). }
exact(proj2 Pair).
Qed.
End QcPN.

Module QcPO.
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
Import QbY4 Qef QbgK QL3 Qd3 Qfb Qb3 QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag QcOc QS8 QUG Qaa QN QkE Q7Y QG QkM Qae QcPN Qaq QaR Qan QKx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiFh input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
forall addr,YlN ev rec addr ->YeC ev rec addr ->
cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,Yhyu a root_msg/\addr=(root_msg+n2w 32)%w) \/
(w2n YG<=w2n bs/\exists owns ptr len,Y7 a bs tx msg fence first owns/\
owns ptr len/\w2n msg+176<=w2n ptr/\YB ptr len addr)) ->
memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcD a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(YVg YA a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yy _)E)LiveCell)as I.
destruct(YfT bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(Ygn3 YA a h t ev cm target r
(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y1v stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y93 a h en ev(YQJ a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YE0 ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfo a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGd true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeV en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YIF input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YsV en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKC en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJf en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg&RootRecord&EqAddr)|(Sponge&owns&ptr&len&R&O&Big&Cell)]].
+exact(YNt en z ev rec addr _ Fr Gap Above Q Stack High).
+subst addr.
destruct(Yhyv a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)
as(Sponge&p&rs&count&b0&ar&lg&tag&f0&j&RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(Yhyw a root_msg RootRecord).
pose proof(YE0 ev bs p rs count b0 ar tx lg tag root_msg f0 j a en
(conj A RootIx)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Actual).
destruct(YiDi input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j
D Hit U P Get ltac:(lia)Sponge target Query Arg Actual)as(_&Kept&_).
exact(YWZ z ev rec _ _ LowWord Stack(eq_trans Kept(proj2(proj2 Q)))).
+pose proof(Yi5K a en bs tx msg fence first owns R Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
destruct(YiFg(fun _ _=>True)input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re)as(_&Keep).
destruct R as(hp&_&_&_&_&_&HeapTop&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len O)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YB in Cell;change(w2n Yz)with scratchStart in HeapTop;lia).
exact(YWZ z ev rec addr _ LowWord Stack(eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End QcPO.

Module QcPP.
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
Import Qef QY Qb3 QaJ QZ Qap QgL Qbm Qai QJ QS8 QcPO QWR QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiFi input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Yj u ev 112=Yj a ev 112/\forall root_msg,Yhyu a root_msg ->Yj u root_msg 32=Yj a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(YiFh input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(Y6k a ev rec Fr Gap St)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(Yhyw a root_msg RootRecord).
destruct(YT9 a ev rec _ Fr Gap St LowWord)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End QcPP.

Module QcPQ.
Import QlB QcP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA Qdg QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL Qai QaE QJ QN QG Qat QY QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

 
Lemma YiFj input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->YbS(dec_clock x)y j ->
exists child rec parent prev rest,
YaK x child rec((parent,prev)::rest) /\YF y parent/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
Yeb x y parent prev/\Yj y parent 112=Yj x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QcPQ.

Module QcPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhY QdZ QY QT QaJ Qdh QiN QaX Qbe Qb4 Qak Qoo QQ QtA Qel Qaf Qao QJ QTw QUl QN Qa2 QQa QjQ Qba Q6r.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma YiFk {F} (s t:state 64 F)p:
allcalls(strlit "op_dispatch")p=[] ->lreach p s YA t ->False.
Proof.
intros Absent At.
pose proof(YfB _ _ _ _ _ _ At
(conj eq_refl eq_refl:YN YA(strlit "op_dispatch")[Yaq]))as Here.
now rewrite Absent in Here.
Qed.

Local Lemma YiFl {F}(s t:state 64 F)g tail:
lreach(If g YahI tail)s YA t ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s YA t.
Proof.
intro At;destruct(YdOL _ _ _ _ _ _ At)as[(Impossible&_)|(w&Guard&Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(YiFk s t YahI eq_refl Branch).
Qed.

Local Lemma YiFm {F}(s t:state 64 F):
lreach YA s YA t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&u&Edge&Rest)];[reflexivity|].
unfold YA in Edge;inversion Edge;subst.
exfalso;exact(YiFk _ _ YvR eq_refl Rest).
Qed.

Theorem YiFn {F}(s caller:state 64 F):
lreach YV s YA caller ->
memory caller=memory s/\globals caller=globals s/\
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yhd s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq YfU Ybv))s YA caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible&_)|(value&V&Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as<-.
set(ready:=Ya5 s)in*.
change(lreach(Seq YfU Ybv)ready YA caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible&_)|[Selection|(next&_&Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(YiFk next caller Ybv ltac:(vm_compute;reflexivity)Finish). }
destruct(YiFl ready caller _ _ Selection)as(Done&RunGuard).
destruct(YiFl ready caller _ _ RunGuard)as(Running&PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible&_)|(pc&_&Test)];[discriminate Impossible|].
destruct(YiFl _ _ _ _ Test)as(_&ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible&_)|(err&_&Call)];[discriminate Impossible|].
pose proof(YiFm _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(Yhd ready ev rec=1);unfold Yhd.
rewrite(YayT ready false _ rec 32 Cur Done),(YayT ready true _ ev 104 Ev Running);reflexivity.
Qed.

Lemma YiFo {F}(s:state 64 F)n:
Yft s n ->n<=Yayu ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yhd s ev rec=1) ->
exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 64=panSem.Word gas/\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(YayG s n Potential)as(ev&rec&tail&Ev&Cur&_&Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=YGA s(ev,rec)+Ygz s tail)in Rank.
unfold YGA in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(Yj s ev 64)as[gas]eqn:Gas.
unfold Ybi in Rank;rewrite Gas in Rank;unfold Yayu in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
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
Import Qe7 BBCopy QfY Qdg QcPR Qff QcA QaJ Qc4 QaX Qbe Qb4 Qak QaF QbB Qa4 QaL QaE QJ Qac Qkt Qso Q1q QUl QN Qat Qba Qlx Q6r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition Y7O {F}(x:state 64 F):=
(exists n,Yft x n/\n<=Yayu) /\
(forall ev,YF x ev ->Ydy x ev).

Lemma YiFp {F}(x a:state 64 F):
Y7O x ->Yl a=Yl x ->
(forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yhd x ev rec=1) ->
Yd8 a/\(forall ev,YF a ev ->YKj(memory a)ev=true) /\
forall op,~YgCk a op.
Proof.
intros((n&P&Bound) &Al)Frame Ready.
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
destruct(YiFo x n P Bound Ready)as(ev&g&Ev&Gas&Cap).
rewrite Ybp in Gas;injection Gas as<-.
destruct(Al ev Ev)as(len&Len&Multiple).
rewrite Ybp in Len;injection Len as<-.
assert(Unique:forall e,YF a e ->e=ev).
{ intros e A;unfold YF in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold Yyf;apply andb_true_iff;split.
+now apply N.eqb_eq.
+now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(Ye4S x ev(Al ev Ev)Cap).
- intros op(e&A&Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.

Lemma YiFq {F}(x y:state 64 F)j:
evaluate(YV,dec_clock x)=(None,y) ->
source_work YI YV(dec_clock x)=Some j ->
~YbS(dec_clock x)y j ->Y7O x ->
Yd8 x/\forall op,~YgCk x op.
Proof.
intros Run W NC Meter.
destruct(YHZ _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiFp x x Meter eq_refl Ready)as(C&_&Safe).
exact(conj C Safe).
Qed.

Definition YiFr {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
~YbS(dec_clock x)y j ->
forall pc(op:word 8),eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w op)) ->
reached driver head YA(Ybm(Ya5(dec_clock x))pc) ->
(List.In(w2n op)YgCi \/w2n op=60 \/List.In(w2n op)YmX) ->
Y7O x.

Lemma YiFs {F}(start head:state 64 F)cut bs tx msg fence first Live:
YiFr start head cut bs tx msg fence first Live ->
Yi0h start head cut bs tx msg fence first Live ->
Yi0e start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
destruct Writer as[In|(Range&Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(YiFq x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site(or_introl Range)))(w2n b)Failure).
Qed.
End QcPS.

Module QcPT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdf QaA QbA QbUq QbUr QbR Qar Qd7 Qje QY QdC QdV QZ Qd5 QQ Qoy QcJ Qn6 Qbj QaI QN Qaq Qas Qaxj Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YiFt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YbM bs tx log bo arr floor ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YOB bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M((hp&old&fresh&warm&L) &Cat)Sub(Before&After&Arr&End&Low)Keys Dom Byte W.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:YcY s hp(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y(Sub b len B)Seg). }
assert(Lay:Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(YgLR s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(YgLP s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al
(conj(N.le_refl _)Max)ltac:(apply Keys;cbn;tauto)ltac:(apply Keys;cbn;tauto)Dom Byte Keep)
as(_&_&_&_&_&_&_&_&BG1&TG1&Block1&Tx1&Warm1&_).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj
(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h&parts&records&zones&os&fs&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway).
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybe s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:YcM t hp dir parts records zones).
{ refine(Ypj s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)ltac:(apply Keys;cbn;tauto)_).
intros b len Piece a C.
pose proof(Ync _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(YuU s hp dir _ _ _ floor Lists Floor b len Piece).
unfold YB in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
split;[exact(YkD s t hp hp _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeOA s t hp hp r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Keep;[right|];
assert(i+8<=72)by(cbn in Off;lia);
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(YeOA s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(Yda s hp index b len Ready Seg).
unfold YB in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End QcPT.

Module QcPU.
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
Import QaA QTS QbUq Qar QdC QaJ QQ Qab Qcu QJ QcPT QvV QcJ QN QG Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Theorem YiFu start a b:
mapped start ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 64)) ->evaluate(YA,a)=(None,b) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbM bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo((Reg&Links) &ev&rec&Fr&Small&Gap&Stack).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLO start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia)Call)
as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[split|exists ev,rec;auto].
- exact(YiFt a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(path_mapped _ _ _ _ M Site)Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(Yf3Z a b bs tx msg fence first hp hp owns hp 0(w2n bs+72)
(proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte(N.le_refl _) (or_intror _)_ Links).
+unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Sub;left;left;right;right;right;right;right;auto.
+intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End QcPU.

Module QcPV.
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
Import QbUv QiF QaJ QQ Qab Qcu QJ QvV Qoy Qb48 QcJ QN QhQ QG Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Lemma YiFv a b:
mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall k,List.In k Yiy ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
memaddrs b=memaddrs a ->be b=be a ->
(forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->
G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split.
- refine(Yet5 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)
M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(YMA a b bs tx msg fence first hp hp owns hp 0(w2n pl)
(proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte Low(or_intror Prefix)_ Links).
+unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros x Lw Hi _;apply W;lia.
Qed.
End Driver.

Theorem YiFw input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)a b op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
Ykf op ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->
YhA start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
let L:=fun s=>(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s) /\Ycj s in
L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L(Reg&Stack).
destruct(YgLY input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St&Keys&_&_&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(conj(YiFv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b
(path_mapped _ _ _ _ M Site)Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End QcPV.

Module QcPW.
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

Import Qoy QaA QgG QbA QgZ QbR Qar Qd7 Qah Qb46 QdC QdV QaJ Qa9 QayU QEe Qd5 QQ Qab Qcu QJ QvV QcJ QayZ QqP QRc Qbj QaI QN Qaq QG Qaz Qby Qfg Qad QbDb Qct.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YiFx input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->Ycj s ->Ycj t/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
let Live:=fun u=>(Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u) /\Ycj u in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Live((Reg&Links) &Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YF8 s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlF;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(YMA s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)
G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,YcY s hp owns items ->
forall a,Yh9 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet3 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcA s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(Yzg s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yesx s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Ync _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(YuU s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YB in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Yda s hp ix b len Ready Seg).
unfold YB in C;apply W;lia.
Qed.

Theorem YiFy input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 92)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
let Live:=fun u=>(Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u) /\Ycj u in
Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(YiFx input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes
D M0 Site _ Call Sub End Geo State).
intros hp H Max(ev&rec&Fr&Small&Gap&Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G&_) &_) &_).
destruct G as(h&old&fresh&warm&L).
change(YF8 s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr&_&HeapMax&BL&TL&MF&Fst&Limit&Bs&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Geo as(_&_&_&TxEnd&Low).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlF;lia).
destruct(YJZ input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).

split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold YSv;lia|lia].
Qed.
End QcPW.

Module Q1T.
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

Import QaA QkP QiF Qar Q1X QdC QaJ QQ Qcu QJ QcPU QcPV QcPW QcJ QN QhQ QG Qaz Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P:= ((Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes/\Yaw s) /\Ycj s).

 
Lemma YiFz(s t:state 64 F):
Live s owns ->
(forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
Live s wide ->Live t wide) ->
YeP s t bs tx msg fence first.
Proof.
intros(((Tables&Packet) &Links) &Stack)Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(Yqu s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide(fun _ _ I=>or_introl I)
(conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.

Theorem YiG0 input ctxt s0 k a b(op:word 8)
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->
(Ykf op \/w2n op=64 \/w2n op=92) ->
YhA start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw a) /\
Ycj a ->
YeP a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(YiFz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(YiFw input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op
D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto)Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiFu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call
(fun p len H=>Incl p len(Sub p len H))Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(YiFy input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes
D M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))End Geo Init).
Qed.
End Q1T.

Module Q3l.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qgd QY QT QU QeZ QBo QaJ Qap QbSM QaU QQ QJg Qbm QaE Qcg QJ Qac Qag Qmq Qoy QcJ QiI Qiu QN Qacj QbEs Qat QEo Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Variables ev rec:word 64.
Let observe:=fun s=>G s/\Ya3 s ev rec.
Lemma YiG1 s t:Yl t=Yl s ->observe s ->observe t.
Proof.
intros Frame((R&Links) &St);split;[split|].
- exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(Yce s t Frame Links).
- exact(YhZ s t ev rec(f_equal(@Yy F)Frame)St).
Qed.
Local Abbreviation keep:=(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem YiG2 s t op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->observe z) ->
evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply YiG1 with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz)).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YiG1 with(s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R)Su).
Qed.

Theorem YiG3 s t current target:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
eval s Yaq=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target ->
(forall x u v,reached YA s(Yh guestFn_get_account)x ->
Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(YiO YA s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=Ya0 s(n2w 71))in*.
eapply YiG2;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YahO as(cost&Route).
pose proof(YdAF YA s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye3m en fin(n2w 71)YgFn(Yh guestFn_op_selfbalance)r observe
(YiG1)
(ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgFn(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached YA s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(Yfav _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St);exact(proj1 St).
- intros x y E;now apply YiG1.
- intros stmt x y o0 fuel Check Mx(R&St)Run0 Flow0.
destruct(Ys5 stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1&Keys&Low0).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr0&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom&_&Byte&_).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low0 p(N.le_trans _ _ _ B Max))R)St1).
- eapply YiG1 with(s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Q3l.

Module QcPX.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaJ QaU Qbq QQ Qbm QaE Qcu Qcg QJ QaV Qac Q3l QcJ Qiu QN Qacj Qat Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition YiG4(s:state 64 F)(byte:word 8)lower:=
let entry:=Ya0 s(w2w byte)in
forall steps dest fn args ret,Ygc(w2w byte)dispatcher=Some(steps,Some(Seq(panLang.Call dest fn args)(panLang.Return ret))) ->
reached YA s(panLang.Call dest fn args)entry ->
forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->YaW res ->lower<=clock z ->L entry ->L z.

Lemma YiG5 s t:Yl t=Yl s ->L s ->L t.
Proof.
intros Same(Reg&ev&rec&Fr&Small&Gap&Stack).
destruct(YiG1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto].
Qed.

Lemma YiG6 s(byte:word 8)lower cost p r z:
let en:=Ya0 s(w2w byte)in
YiG4 s byte lower ->Ygc(w2w byte)dispatcher=Some(cost,Some p) ->
YaEY p=true ->reached YA s p en ->
evaluate(p,en)=(r,z) ->Yaf r ->lower<=clock z ->L en ->L z.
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
apply(YiG5 u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _)in Exec;[destruct(_<=?_)in Exec|];injection Exec as _<-;reflexivity.
- apply(YiG5 en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _<-;reflexivity.
Qed.

Theorem YiG7 s t(byte:word 8)lower:
eval s Yaq=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->YiG4 s byte lower ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time(Reg&ev&rec&Fr&Small&Gap&Stack).
set(en:=Ya0 s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))Yzz)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEZ in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Ygc(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(Yk4 _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
pose proof(YiO YA s s t _(proj1 M) (reached_root _ _)Fetch Call)as At.
assert(Here:reached YA s p en)by exact(YdAF _ _ en(w2w byte)eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:Yaf r).
{ destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(w2w byte)k(proj1 M)Fetch Call W)as(y&j&J& [(rv&Ret&_)|(exn&h&Throw&_)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as ->_;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as ->_;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(YaO _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(YiG1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(YiG6 s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz&next&cursor&Record&Low&Fits&Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->Yaf o ->G y/\Ya3 y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as<- <-;exact(conj Gz Sz). }
destruct(YiG2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t(w2w byte)
Fetch M Record Low Fits Own Room Transfer Call)as(End&S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End QcPX.

Module Qlg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkP Qi4 QfY QiF Qdg QY QaJ Qc4 QaX Qbe Qb4 Qak QaF QoH QbB Qa4 QQ QaL Qjo Qab QaE Qcu QJ Qag Qmq Qkt QPH Qso Q1T QcPX Qe4 QkK QcJ QN Qat Qba Qct Qrt Qe7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Definition YiG8 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j ->YiEn x ->YeP x y bs tx msg fence first) /\
(~YbS(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
let a:=Ybm(Ya5(dec_clock x))pc in
~YeJ a b ->List.In(w2n b)Yfw ->~Ymr a(w2n b) ->
reached driver head YA a ->
forall u,evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
(~YNI a(w2n b) ->
YbR start y ->
(YiEw a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiEt a u bs tx msg fence first) /\
(~List.In(w2n b)YnS ->Ynr bs tx msg fence first y))).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

 
Definition Y7N(a:state 64 F) (op:word 8)lower:=
forall wide:word 64->N->Prop,(wide=owns \/YNI a(w2n op) \/
List.In(w2n op)YnS) ->
(forall p len,owns p len ->wide p len) ->
YiG4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.

Definition YzX(s:state 64 F)lower:=forall a u(op:word 8),
reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
w2n op=71 ->Ym5 owns a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
L a ->YeP a u bs tx msg fence first.

 
Definition YiG9(s:state 64 F)lower:=
forall a b(op:word 8),reached driver s YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->~YeJ a op ->
List.In(w2n op)Yfw ->evaluate(YA,a)=(None,b) ->
lower<=clock b ->YdD L s a(lower+1) ->L a ->
(YNI a(w2n op) \/List.In(w2n op)YnS) ->
YeP a b bs tx msg fence first.

Lemma YiGA(s:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->Ym5 owns s ->
YzX s lower ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
List.In(w2n op)Yfw ->Y7N a op lower) ->
YiG9 s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71/\Ym5 owns a))as[(Byte&Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(Yxq _ Writer)as(_&_&Ar&_).
assert(Info:~Ykf op/\w2n op<>64/\w2n op<>74).
{ unfold Ykf;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr&Hash&Ne).
assert(Operands:forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(Yesq a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:Yy a<>Yy s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
pose proof Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybi,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash(or_introl Writer)Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(YiFz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(YiG7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch
(path_mapped _ _ _ _ M At) (Incl packet bytes Owned)Room(Leaf wide(or_intror Light)Incl)E Time Init).
Qed.

Lemma YiGB(start s:state 64 F)lower(I:state 64 F->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->Ym5 owns s ->
YzX s lower ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
List.In(w2n op)Yfw ->Y7N a op lower) ->
YiG8 start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x) ->
YiEx start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&Other).
destruct Lx as(Lx&_).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(YiG5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl(proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:YdD L s a(lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(YiGA s lower M Owned Room EmptyHead TargetHead Balance Dispatch
a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.

Lemma YlD {F}(Live:state 64 F->Prop)s a lower:
YdD Live s a(lower+1) ->YdD Live s a lower.
Proof.
intros(x&Past&On&Time&Eq&Hist).
exists x;exact(conj Past(conj On(conj(N.le_trans _ _ _(N.le_add_r _ _)Time)(conj Eq Hist)))).
Qed.
End Qlg.

Module QcPY.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qhh QY Qbb Qn6 QaI QVM QaR QN Qas QaQ Qad.
Open Scope N_scope.

 
Lemma YiGC {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:
Y7 s bs tx msg fence first owns ->
Ycb s other_bs other_tx msg f lo key ->
Ycb s bs tx msg fence first key.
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
End QcPY.

Module QcPZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QkP Qi4 QfY Qdg QaJ Qc4 QaX Qbe Qb4 Qak QbB Qa4 QaL Qjo QaE Qcu QJ Qkt QcPS QPH Qrt Qlg Qe4 QN Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import QcNS QcPY QcNR QaR QbY QcZ QY Qac Qb6 QaF.

Definition YiGD {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j ->YiEn x ->YeP x y bs tx msg fence first) /\
(~YbS(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
let a:=Ybm(Ya5(dec_clock x))pc in
~YeJ a b ->List.In(w2n b)Yfw ->~Ymr a(w2n b) ->
reached driver head YA a ->
forall u,evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
YbR start y ->
(w2n b=240 \/w2n b=245) ->YiEw a u(w2n b) ->YiAc a u msg).

Lemma YiGE {F}(a:state 64 F)v:
List.In v Yfw ->~YNI a v ->~List.In v YnS ->
(v=60 \/List.In v YmX) /\~Yd8 a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v YmX).
{ unfold YNI in Heavy;unfold Yfw in In;unfold YnS in Outside.
unfold YmX;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold YNI;tauto].
Qed.

Lemma YiGF {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):
(forall y,Live y ->exists owns,Y7 y bs tx msg fence first owns) ->
YiFr start head cut bs tx msg fence first Live ->
YiGD start head cut bs tx msg fence first Live ->
YiG8 start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns&Rt).
assert(Ru:Y7 u bs tx msg fence first owns)
by exact(Ya1 y u bs tx msg fence first ltac:(rewrite End;reflexivity)owns Rt).
destruct(Trace msg Contract)as(b0&tx0&f&lo&K).
exact(YiGC u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(YiGE a _ Writer Heavy Outside)as(Range&Fail).
exfalso;apply Fail;exact(proj1(YiFq x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QcPZ.

Module Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QfY QY Qaqa QcPR QaJ QaX Qbe Qb4 QaF QaY QbB Qa4 QaL QJ Qac Qiv QcPS Qso QN Qa2 QG Qba Qlx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YiGG {F}(s t:state 64 F):
follows_route dispatch_edges YV s YA t ->
lreach YV s YA t.
Proof.
intros R.
assert(L:lreach YV s YV s)by constructor.
do 7(
let q:=fresh "q" in let u:=fresh "u" in
destruct R as(q&u&D&Edge&R);injection D as<-;
destruct(YdOJ _ _ _ _ Edge)as[Step|(f&args&ls&rt&Bad&_)];
[pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_& ->);exact L.
Qed.

Lemma YGa {F}(start a x:state 64 F):
code start=Yi ->reached QG.entry_call start YA a ->
Yl a=Yl x ->Y7O x ->
Yd8 a/\forall ev,YF a ev ->YKj(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(YeF _ _ _ _ start a dispatch_iteration_route Code Site)as(iter&_&Route).
destruct(YiFn iter a(YiGG _ _ Route))as(Mem&Gl&Flag).
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yhd x ev rec=1).
{ unfold Yhd,Ybi,Yj;rewrite<-M,<-G,Mem,Gl;exact Flag. }
destruct(YiFp x a Meter Frame Run)as(C&S&_).
exact(conj C S).
Qed.

Definition Ykb {F}(head:state 64 F)lower(Live:state 64 F->Prop):=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->
lower+1<=clock x ->live_history Live head x ->
forall a(op:word 8),Yl a=Yl x ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
(List.In(w2n op)YgCi \/w2n op=60 \/List.In(w2n op)YmX) ->Y7O x.

Lemma YiGH {F}(start head:state 64 F)lower bs tx msg fence first Live:
Ykb head lower Live ->
YiFr start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (Ybm(Ya5(dec_clock x))pc)op eq_refl Site Fetch Range).
Qed.
End Qov.

Module QcPa.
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
Import BBCall QbRM BBCopy QtI Qdg QcOP QbRG Qb3 QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qs2 QbB Qa4 QaL QbP Qjo Qai QaE QcNH QJ QcOV QN QAu QG Qat Qav.
Import QcNS.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition YiGI(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad a ev ->
forall z,YiA8 a z ev rec(w2n op) ->u=set_locals(locals a)z ->
YiDD a u ev rec ->YiDO a u ev rec ->YUk start a a u ev rec tail lower/\YiAe a u.

Theorem YiGJ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YiGI start lower ->YiDE start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(YiDQ input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End QcPa.

Module QcPb.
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
Import BBCall QbRM BBCopy QtI Qc0N Qbvi Qdg QcPa QcOP QcOZ QbRG Qb3 QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qaj Qkb QbB Qa4 QQ QaL QbP Qjo Qab Qai QaE QcNH QAe QJ Qy3 QcOW QcOV QN QAu QG Qat Qav.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Theorem YiGK input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YiGI start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(YiDT a u ev rec Ma Fr Gap Open)as Resume.
destruct(YiDW false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)
as(_&_&Capture&Obs& (caller&V&Q&Fits&Fields) &Address&child&cr&msg&Act&C&Fc&G&L&Link&B).
split;[|exact Address].
refine(conj Obs(conj(YhGi caller u ev rec tail root stack Nest(proj1(proj1 Q))Fits(fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End QcPb.

Module QcPc.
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
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr QcNp QcNr QcNt QcLS QcNu Qsz QcNT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qac Qb3 Qap Qjk QjT QcNm QcJv Qe7 QbM Quk Qs2 QbY QbP Qkb Qau Qqk Qy3 QcNM QbT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiGL input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi6P start lower ->YmD start lower ->YiBe start lower ->YiBd start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold YnS in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w(w2n op))) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6S input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBT input ctxt s0 k lower a u e e ev rec Yg6(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w(w2n op))) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiBm input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiBo _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(YiBk start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)
as[Ok|(z& (en&mid&Reach&ReturnG&Quiet&Origin&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiAh(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live)Fits
(proj2(proj1 Live))(or_introl Quiet)ReturnG(N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End)ltac:(intuition congruence)Ex(fun _=>conj Quiet(conj Origin Operand))ltac:(intro Contra;contradiction)).
Qed.
End QcPc.

Module QcPd.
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
Import QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qaj Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QG.
Import SourceSemantics Parameters.
Import QcL4 QwN QbEK Qkb Qj8 Qaj QG QjT QbhT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Theorem YiGM input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yvt s ev rec ->Yad s ev ->Yj t ev 112=Yj s ev 112.
Proof.
intros D start U P Site Fetch Run Time
(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k s D Site)as(block&Hb&Floor).
rewrite Bs in Hb;injection Hb as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(YgpX input ctxt s0 k YA s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root YA s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YJv input ctxt s0 k YA s h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgUz input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi33 input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log
(fun h' mid H E Path=>YZN input ctxt s0 k YA s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2&_&_&_&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QcPd.

Module QcPe.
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
Import Qid QjA QaF Q3y QdX Qfv Qkz Qb3 QVE QaJ Qap QbM Qaj QwN QbEK QSX QOl Qkb QcNU QQ QbT Qbm Qab Qai QJ Qaa QN Q1p QGL QG QUG QWR Qfb QY Qac.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YiGN input ctxt s0 k lower(a u:S)ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->(op=49 \/op=63 \/op=59) ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YRf a ev rec ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YAT)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(Y6k a ev rec Fr Gap St)as(_&Hand&_).
pose proof(YcD a ev rec St)as Floor0.
refine(YVg YA a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t ev 112=Yj h ev 112).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(YiB4 input ctxt s0 k _ YCl h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- exact(YiB4 input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiB7 input ctxt s0 k _ YBo size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
destruct(Y6k t ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite<-Slot.
Qed.
End QcPe.

Module Qua.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YiGO input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
YNI a(w2n op) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->qbb a ev rec u/\
(~List.In(w2n op)YmX ->Yj u ev 112=Yj a ev 112).
Proof.
intros D start U P Warm(Self&Log&Destr&Transient&Storage&Writes&Core)
head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u/\Yj u ev 112=Yj a ev 112) ->
qbb a ev rec u/\(~List.In(w2n b)YmX ->Yj u ev 112=Yj a ev 112))
by(intros(Q&Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E&Buf)|(I&Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)
as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(YiFi input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(YiAp input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(Yi37 input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(YiGM input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(Yhz9 input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap
(Yi25 input ctxt s0 k a ev rec D Site Tab)). }
exact(Yhyr input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap
(Yi25 input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(Yi0q input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(Yi0p input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&aa&ak&Linked&_).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yi0n input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak
D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)
as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof Ex as((Act2&_) &_).
unfold YF in Act,Act2;rewrite Act2 in Act;injection Act as<-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YhzV input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap
(Yhzd input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(YiBB _ _ _ Warm(YiBC _ _ _ Core)Acc
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(YiGN input ctxt s0 k lower a u ev rec(w2n b)D U P Site
ltac:(tauto)Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiB6 input ctxt s0 k lower a u ev rec(w2n b)D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBD[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl))
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YiGN input ctxt s0 k lower a u ev rec 59 D U P Site
(or_intror(or_intror eq_refl))Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiB8 input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiBD[60;59]_ _ 60 Warm Core(or_introl eq_refl)
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YiBY input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(Yi2k _ a u ev rec l(w2n b)M Site Range Fetch(path_mapped _ _ _ _ M Site)
Fr Gap Ex Logs Pb Arena Buf Body).
Qed.

Lemma YiGP input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
YNI a(w2n op) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->Ydw a u ev rec/\Yad u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(YiGO input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End Qua.

Module QtJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qk0 Qjj BBCopy QqV QcPb QcPa QcOP Qau Qb3 QaJ QaX Qbe Q5g Qb4 Qaj QcO QQ QaL QbP Qjo QjZ QcO2 Qai Qcz QcPc Qaf Qao QJ Qkt QcK7 QPH Qe4 Qua Qaa QN QjM QG QpI Qil Quk Qvc QtU Qav.
Import Qrt QbY Qkb Qs2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Lemma YiGQ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YS0[60;59]start lower ->
YBk start lower ->YAv start lower ->YiBd start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YiBA _ _(YiBC _ _ _ Core))as Calls.
exact(YiGL input ctxt s0 k lower D U P(Yi6c _ _(Yi7y _ _ Calls))Head
(YiCA input ctxt s0 k lower D U P Calls Head(YiF4 _ _ Paid)
(YiF5 _ _ M Paid)
(YiDG input ctxt s0 k lower D U P Head Cr
(YiGJ input ctxt s0 k lower D U P
(YiGK input ctxt s0 k lower D U P))))).
Qed.

Import Qe7 Qc4 QbB QAu Qa4 Qat QaE Qjo Qak QbM Qap Qdg.

Definition payment_rejected(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
Y8(dec_clock x) ->List.In(w2n op)YnS ->~YiEw a u(w2n op) ->
forall ev rec,Yay a ev rec ->Yad a ev ->
YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Lemma YiGR input ctxt s0 k head lower bs tx msg fence first Live:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->YmD start lower ->YqB start lower ->
YiBd start lower ->YgBJ start lower/\payment_rejected start lower ->YiEx start head lower bs tx msg fence first Live ->
YiEq start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch(Dispatch&Reject)Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop&Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass&Other).
pose proof(YBg(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[I _];contradiction).
pose proof(Yn _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Arena:Y8 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl
(Yn _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y9o(w2n fp)(globals(Ybm(Ya5(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybm(Ya5(dec_clock x))pc)p s ->
YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6P start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6W _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(YNI a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New&Outside).
destruct(classic(List.In(w2n b)YnS))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qkb.qbb a ev rec u \/Qs2.YUk start a a u ev rec tail lower/\
YiEs a u bs tx msg fence first).
{ destruct(classic(YiEw a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(Yer x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yd8(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YNI;do 7 right;left;exact(conj(eq_sym Q)C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yer x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_&_&Tag&_).
destruct(proj1(Kind fresh(proj1(proj2 Cu)))Tag)as(Create&Address).
exact(YiEu a u bs tx msg fence first Address(New Create)
parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(Yi0L u(YjJ(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(YiEv start a u lower bs tx msg fence first ev rec tail root stack
(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill)))Nest Step Pass
(Yi0L x a bs tx msg fence first eq_refl Keys)). }
pose proof(YiGP input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out&Obs) &_).
pose proof(proj1 Out)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0L u(YjJ(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yi0E bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill)))Nest Et Ct Obs Pass
(Yi0L x a bs tx msg fence first eq_refl Keys)).
Qed.
End QtJ.

Module Qmh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QY QbY Qkt Qm5 Qhh Qba QcZ.
Open Scope N_scope.
Definition YkZ {F} bs tx msg fence first(s:state 64 F)ev:=
exists pm addr,Yj s ev 112=panSem.Word pm/\Yj s pm 32=panSem.Word addr/\
(YcL bs addr \/Ycb s bs tx msg fence first addr) /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

 
Definition YsM {F}(s:state 64 F)ev rec tail:=
(Yj s rec 16=panSem.Word(n2w 2) /\Yj s ev 112=Yj s rec 40) \/
exists(p:word 64)r m pm,List.In(p,r)tail/\Yj s r 16=panSem.Word(n2w 2) /\
Yj s r 40=panSem.Word m/\Yj s ev 112=panSem.Word pm/\
w2n ev+280<=w2n(pm+n2w 32)%w/\Yj s pm 32=Yj s m 32.

Lemma YtT {F}(s:state 64 F)bs tx msg fence first ev rec tail:
YaK s ev rec tail ->Ynr bs tx msg fence first s ->
YsM s ev rec tail ->YkZ bs tx msg fence first s ev.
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
End Qmh.

Module QcPf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU QeZ Qb3 QtM QN4 QCs Qym QaJ QZ Qap QaU QtZ Qbq QQ Qbm QaE Qag QWR Qkw QN Qat QkM QO6 QHT Qgy.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.

Definition slot_state {F}(origin x:state 64 F)ev rec:=Yay x ev rec/\Yj x ev 112=Yj origin ev 112.
Lemma YiGS {F}(origin x y:state 64 F)ev rec:
Yy y=Yy x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(Yer x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.

Lemma YiGT {F}(s t:state 64 F)ev rec op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->slot_state s z ev rec) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(Y6k s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yj;fold a.
set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma YiGU {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yay s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yay t ev rec/\Yj t ev 112=Yj s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(Ye2b s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev&R&Empty&Placed) &Bank&Record).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye2X s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem YiGV {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yay t ev rec/\Yj t ev 112=Yj s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yay x ev rec/\Yj x ev 112=Yj s ev 112).
refine(Ye2a ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(Yer x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(YYV stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(Y6k x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);
exact(eq_trans(YfAn stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Good)Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(YiGU x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.

Lemma YiGW {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
slot_state origin t ev rec.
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
apply(YiGS origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(YiGU en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans K W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Theorem YiGX {F} exchange(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya0 s(n2w(YKz exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(Ye3q exchange)as(Route&Look).
apply(YyN en z _ _ _(fun x=>slot_state s x ev rec)r Route Look eq_refl M
(fun x y=>YiGS s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange;
[refine(Ye3V ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|
refine(Ye3U ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];
first[exact(fun x(w:slot_state s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>YiGS s x y ev rec)
|exact(fun x y a b i j sp r=>YiGW s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split;
[exact(YYV stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(Y6k x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);
exact(eq_trans(YfAn stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Fw)W)). }
exact(YiGT s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.

Theorem YiGY {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(YiGT s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGV b(Ya0 s(n2w b))z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End QcPf.

Module QcPg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT Qah QU Q1a Q0Q Qfb Qb3 QtM QaJ QZ Qap QJe QJa QlJ QGQ QII QXS QaU Qa1 Qbq QQ Qbc Qbm QKy Qag QWR QcPf QN QkM Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiGZ {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yay s ev rec ->evaluate(YPn,s)=(r,t) ->Yaf r ->
slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yay u ev rec).
{ apply(Ye1P s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yz)with scratchStart in Fit;lia]. }
assert(Flow:YaW r)by(destruct r;exact Good||exact Logic.I).
destruct(Y6k u ev rec Fr Gap Lu)as(Cls&_&_&Apart&_).
pose proof(YfAn YQu u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(Ye1Q s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold Yj;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n Yz)with scratchStart in Fit.
destruct Fr as(_&HiEv&_);change(w2n ev+280<=2965299200)in HiEv.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiGa {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yay s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVB s nbytes Arg)in Run.
destruct(Y6k s ev rec Fr Gap(conj Stack(conj Bank Packet)))as(Cls&_&_&Apart&_).
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(YYV(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+exact(YfAn _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Good).
- pose proof(YYV(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YfAn _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YiGZ u t ev rec hp nbytes r(YQ _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem YiGb {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yay s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(YiGa en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(Yer u t ev rec End Next)|unfold Yj;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.

Theorem YiGc {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(YiGT s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGb b(Ya0 s(n2w b))z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QcPg.

Module QcPh.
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
Import QKI QPb QY Qd3 Qj8 Qet QaJ QZ QaF QSN QtZ QgF QQ QbP Qbm Qzm Qcu QJ QN QG QkM Qtn.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.



Import Qb3 QtM Qap QaX QaE Qat QeZ Qgy Qac Qb4 QeF Qeo QaU.

Import QWR QcPg QcPf QMM Qae QbaD Q89 Qfb Qi5.
Local Opaque Yws YcH.

Theorem YiGd input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8)hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->Yay a ev rec ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(YA,a)=(None,out) ->
Ydw a out ev rec/\Yj out ev 112=Yj a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcD a ev rec Sx)as Low.
assert(B:YpZ(w2n op)=true ->Ydw a out ev rec)
by(intro Test;exact(Ye3u a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(Yhys a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(YiGc a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(YiGY a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(Yhyt input ctxt s0 k a out root stack ev rec tail op D Site(or_introl LoadOp)Fetch M N Sx Call).
- exact(Yhyt input ctxt s0 k a out root stack ev rec tail op D Site(or_intror Jump)Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(YiGX ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(YgWl a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other&Active&Test)].
+exact(Yfg5 a out ev rec op E Fetch M Fe Gap Sx Call).
+unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg43 a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QcPh.

Module QcPi.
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
Import Qb2 QdA Qaq Qhh QaR QVM Qbj Qas Q4J Qad.
Open Scope N_scope.

Lemma YiGe(owns:word 64->N->Prop)key:
aligned 3 key ->Yb5 20 owns key ->
forall j,j=0 \/j=8 \/j=16 ->
exists b n,owns b n/\w2n b<=w2n key+j/\w2n key+j+8<=w2n b+n.
Proof.
intros Al(Size&Cover)j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _(ex_intro _ j(conj Small eq_refl)))as(b&n&O&Fit).
unfold YB in Fit;rewrite(Yns key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.

 
Lemma Y5H {F}(s:state 64 F)bs tx msg fence first owns key:
Y7 s bs tx msg fence first owns ->
aligned 3 key ->w2n msg+176<=w2n key ->Yb5 20 owns key ->
Ycb s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(YiGe owns key Al Cover 0(or_introl eq_refl))as(b0&n0&O0&L0&H0).
destruct(YiGe owns key Al Cover 8(or_intror(or_introl eq_refl)))as(b1&n1&O1&L1&H1).
destruct(YiGe owns key Al Cover 16(or_intror(or_intror eq_refl)))as(b2&n2&O2&L2&H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key/\len=24);split;[|right;auto].
apply(Yf2g s bs tx msg fence first owns(fun b len=>b=key/\len=24)R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k(-> & ->)Seg.
destruct(proj1 G r I)as((Base&_&Wide&Contents) &Away).
pose proof(YcA s hp _ _ _ _ Contents Base Wide c k Seg)as(_&Size&_).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold YU in*;lia.
- intros b len(-> & ->).
destruct R as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b0 n0 O0)as(B&_).
pose proof(Bounds b2 n2 O2)as(_&_&T).
split;[lia|split;[reflexivity|intros hp P]].
unfold Yo in H,P;rewrite H in P;injection P as<-;lia.
Qed.
End QcPi.

Module Qj1.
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
Import QcPi Qmh QdA QaR Qm5 QY Qap QZ.
Open Scope N_scope.

Definition Yi4 {F}(head:state 64 F)msg owns:=
forall key,Yj head msg 32=panSem.Word key ->Yb5 20 owns key.

 
Definition YiGf {F}(head x:state 64 F)bs msg ev:=
exists pm key,Yj x ev 112=panSem.Word pm/\Yj x pm 32=panSem.Word key/\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\
(YcL bs key \/
Yj head msg 32=panSem.Word key/\aligned 3 key/\w2n msg+176<=w2n key).

Lemma Yt7 {F}(head x:state 64 F)bs tx msg fence first ev owns:
Yi4 head msg owns ->
Y7 x bs tx msg fence first owns ->
YiGf head x bs msg ev ->
YkZ bs tx msg fence first x ev.
Proof.
intros Root R(pm&key&Link&Field&Place&Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At&Al&Low)];[now left|right].
exact(Y5H x bs tx msg fence first owns key R Al Low(Root key At)).
Qed.

Lemma YiGg {F}(head x:state 64 F)bs msg ev pm parent:
YH parent ->
Yj x ev 112=panSem.Word pm ->
Yj x pm 32=panSem.Word(parent+n2w 240)%w ->
w2n ev+280<=w2n(pm+n2w 32)%w ->
YiGf head x bs msg ev.
Proof.
intros(Low&High&_)Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240/\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qj1.

Module QcPj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qbb5 QY QgA Qh7 QZ QbP Qkt Qmh Qj1 Qi8 QoN.
Open Scope N_scope.
Local Opaque evaluate.

Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

 
Definition YiGh(s:S) (frames:list(word 64*word 64)) :=
forall prefix p r rest,frames=List.app prefix((p,r)::rest) ->
YiGf head s bs msg p \/YsM s p r rest.

Lemma YiGi s p r rest:
YiGh s((p,r)::rest) <->
(YiGf head s bs msg p \/YsM s p r rest) /\YiGh s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All((p,r)::pre));cbn;now rewrite<-E.
- intros(H&T) [|a pre]q u xs E;cbn in E.
+injection E as<- <- <-;exact H.
+injection E as _ E;exact(T pre q u xs E).
Qed.

Lemma YiGj(s t:S)ev rec tail root stack tx fence first:
nested_frames root stack((ev,rec)::tail) ->Yeb s t ev rec ->
Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->Yi09 bs tx msg fence first s p r) ->
YiGh s((ev,rec)::tail) ->YiGh t((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(YpO _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->
forall i,List.In i YayD ->Yj t u i=Yj s u i)
by(intros q u I i W;exact(Obs _(Links(q,u)I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(YgYd _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in A;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u[Eq|I];[injection Eq as<- <-;lia|].
pose proof(proj1(Ylv _ _ _ _ _ N q u I)).
pose proof(YgYd _ _ _ N q u(or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:Yj t p 112=Yj s p 112).
{ destruct I as[Eq|J];[injection Eq as<- <-;exact Active|].
destruct(Ylv _ _ _ _ _ N p r J)as(B&_&Roof&_).
pose proof(YgYd _ _ _ N p r(or_intror J)).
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

Lemma YiGk(s:S)ev rec tail child top cm pm:
YiGh s((ev,rec)::tail) ->
Yj s child 112=panSem.Word cm ->
Yj s ev 112=panSem.Word pm ->
Yj s cm 32=Yj s pm 32 ->
w2n child+280<=w2n(cm+n2w 32)%w ->
YiGh s((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply YiGi;split;[|exact Frames].
destruct(proj1(proj1(YiGi s ev rec tail)Frames))as
[(p&k&A&B&_&Src)|[(Tag&Ptr)|(q&r&m&p&I&Tag&Slot&Ptr&_&Same)]].
- rewrite Parent in A;injection A as<-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as<-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End QcPj.

Module QkC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY QgA QbY QaF QbP Qkt Qmh QcPj Qj1 Qcy Qba.
Open Scope N_scope.
Local Opaque evaluate.

Import alignment.

Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

Definition YoI(s:S):=forall ev rec tail,YaK s ev rec tail ->
YiGh head bs msg s((ev,rec)::tail).

Lemma YiGl:
Yne head ->
(forall ev,YF head ev ->Yj head ev 112=panSem.Word msg) ->
(exists key,Yj head msg 32=panSem.Word key/\aligned 3 key=true/\w2n msg+176<=w2n key) ->
YoI head.
Proof.
intros(e&r&E&R&Tag)Pointer(key&Cell&A&Floor)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Yls _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply YiGi;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros[|i pre]p q rest Bad;discriminate Bad.
Qed.

Lemma Yt8(s:S)ev rec tail:
YoI s ->YaK s ev rec tail ->~YsM s ev rec tail ->
YiGf head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(YiGi head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.

Lemma YiGm(s:S)ev rec tail:
YaK s ev rec tail ->YiGh head bs msg s((ev,rec)::tail) ->YoI s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.

Lemma YiGn(s t:S)ev rec tail root stack tx fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yeb s t ev rec ->Yj t ev 112=Yj s ev 112 ->
Yj t msg 32=Yj s msg 32 ->
Ynr bs tx msg fence first s ->YoI s ->
YiGh head bs msg t((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(YiGj head bs msg s t ev rec tail root stack tx fence first N O A M
(Keys ev rec tail C)(Old ev rec tail C)).
Qed.

Lemma YiGo(s t:S)child top ev rec tail root stack tx fence first:
YaK s child top((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->
YaK t ev rec tail ->Yeb s t ev rec ->
Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->
Ynr bs tx msg fence first s ->YoI s ->YoI t.
Proof.
intros C N Ct O A M Keys Old.
apply(YiGm t ev rec tail Ct).
exact(YiGj head bs msg s t ev rec tail root stack tx fence first N O A M
(fun p r I=>Keys child top _ C p r(or_intror I))
(proj2(proj1(YiGi head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End QkC.

Module QcPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qyn Qbd3 QFa QZ1 Qbf8 QBY Qbck Qdg QY QU QgA Qh7 QZ QbY QaF QbP QJ Qkt Qmh QcPj Qj1 QkC Qba Qi8.
Open Scope N_scope.
Local Opaque evaluate.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(YoI head bs msg).
Local Abbreviation Keys:=(Ynr bs tx msg fence first).









Lemma YiGp(start s t:S)child top parent prev tail:
YbR start s ->YaK s child top((parent,prev)::tail) ->
YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
Yeb s t parent prev ->Yj t parent 112=Yj s parent 112 ->
Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Ptr Cell Old Targets.
refine(YiGo head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(Ypy s t parent prev _ _ More(proj1(YpO _ _ _ _ _ Sub))Obs).
Qed.

Lemma YiGq(start s t:S):
YbR start s ->
(forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yeb s t ev rec/\Yj t ev 112=Yj s ev 112) ->
Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev&rec&tail&root&stack& ((Act&Cur&_) &_) &Nest&Ch&_)Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A&C&Obs&Ptr).
apply(YiGm head bs msg t ev rec tail).
- exact(conj A(conj C(Ypy s t ev rec _ _ Ch(proj1(YpO _ _ _ _ _ Nest))Obs))).
- exact(YiGn head bs msg s t ev rec tail root stack tx fence first
(conj Act(conj Cur Ch))Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End QcPk.

Module QcPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdg QY Qfb Qb3 QaJ QZ Qc4 QaX Qbe Qb4 QaF QcO QbB Qa4 QQ QaL QbP Qcm Qab QaE Qcu QnH QJ Qac Qag QcK8 Qkt QcPh QkC QcPk Qaa QaR QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Import Qak Qjo QnY.

Definition YiGr {F}(x y u:state 64 F)j pc:=
~YbS(dec_clock x)y j/\
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\
y=YjJ(dec_clock x)u pc.

Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(YoI head bs msg).

Definition YiGs:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->T x ->
T y/\Yj y msg 32=Yj x msg 32.

Definition YiGt:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->T x ->
(YbS(dec_clock x)y j \/
(exists pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
YiGr x y u j pc/\reached driver head YA a/\
reached QG.entry_call start YA a/\
eval a Yaq=Some(ValWord(w2w op)) /\ ~YeJ a op/\
evaluate(YA,a)=(None,u) /\ Yl y=Yl u)) ->T y/\Yj y msg 32=Yj x msg 32.
End Driver.

Theorem YiGu input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->
YiGt start head cut bs tx msg fence first Live ->
YiGs start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YnJ _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&byte&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(YlR _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(Yn _ _ _ _ _ _ At Here)as Site.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
destruct(classic(YeJ a byte))as[Test|No].
2:{ assert(Path:YiGr x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(YbMO(dec_clock x)y(proj1 Mi)Run)as[(mid&fin&Sel&Done&Fm&FinRun& ->)|(q&v&Q&E&Y)].
- exfalso;apply NC.
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as<-;fold a in E;rewrite Call in E;injection E as<-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns&hp&old&fresh&warm&H&Al&Hi&_&_&_&Msg&Bound&_).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl LiveX)as Entry.
destruct(YiGd input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)
as((EndStack&Obs) &Ptr).
destruct(YFu a u ev rec hp byte Test Fetch Mi Fr(YcD a ev rec Entry)
Gap(proj1 Entry)H Hi Call)as(_&_&Keep).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
refine(YiGq head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yer u y ev rec(f_equal(@Yy _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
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
Import QTS QbEv QbEu QbDa QIi QwH Q4m Q5m QY Qah Qd3 Qj8 Qfb Qb3 QaJ QZ Qap Qmz QayU QEe QgF QQ Qbm Qab QJ QcKB QWR QaR QN QG QkM Qaz Qby Qfg QSk QbDb.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Import SourceSemantics.
Import ListNotations.
Import HostMemory.

Lemma YiGv {F}(s:state 64 F)ev rec a:
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
w2n a+8<=scratchStart ->
YlN ev rec a/\YeC ev rec a/\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(YcD s ev rec L)as Low.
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

Lemma YiGw input ctxt s0 k s t ev rec(op:word 8)bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(w2w op)) ->Yi0V op ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Y7 s bs tx msg fence first owns ->w2n(YE bs)+64<=w2n tx ->
evaluate(YA,s)=(None,t) ->
Ydw s t ev rec/\Yj t ev 112=Yj s ev 112/\Yj t msg 32=Yj s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live
(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&Bs&_)End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(YcD s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y6k s ev rec Fr Gap Live)as(Class&Hand&Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply Yq;pose proof(w2n_lt hp);lia).
destruct(YiGv s ev rec key Fr Gap Live ltac:(lia))as(Ck&Hk&Lk).
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(Y5m input ctxt s0 k s D Site)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
destruct Ar as[A|A].
+assert(C:YfJW(w2w op)=true/\YZJ(w2w op)=true).
{ change(YfJW(n2w(w2n op))=true/\YZJ(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YSH input ctxt s0 k s t ev rec _ D Site(proj2 C)Fetch M Fr Gap Live Call)|split].
*exact(YfU7 input ctxt s0 k s t ev rec addr ws _ D Site(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(YfU7 input ctxt s0 k s t ev rec key ws _ D Site(proj1 C)Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
+destruct(YfbC _ A)as(C&Pr).
split;[exact(YSH input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
*exact(Yfb3 input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
*exact(Yfb3 input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
- rewrite B64 in Fetch.
split;[exact(YSH input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call)|split].
+exact(YfNV start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfNV start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia)ltac:(right;lia)Lk Call).
- rewrite B92 in Fetch.
split;[exact(YfUF input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+exact(YfUJ input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+destruct(YJZ input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.QbDb.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
apply(W key);[unfold YSv;lia|lia].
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
Import Qdg QY Qfb Qb3 QaJ QZ Qc4 QaX Qbe Qb4 QaF QcO QbB Qa4 QQ QaL QbP Qcm Qab QaE Qcu QnH QJ Qac Qag QcK8 Qkt QcPh QkC QcPk Qaa QaR QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Import QcPl QcPm QcKB Qj8 Qap Qaj Qb6 Qaz.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(YoI head bs msg).

Definition YiGx(other:S->word 8->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->T x ->
(YbS(dec_clock x)y j \/
(exists pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
YiGr x y u j pc/\reached driver head YA a/\
reached QG.entry_call start YA a/\
eval a Yaq=Some(ValWord(w2w op)) /\ other a op/\
evaluate(YA,a)=(None,u) /\ Yl y=Yl u)) ->T y/\Yj y msg 32=Yj x msg 32.
End Driver.


Definition YiGy {F}(a:state 64 F)(op:word 8):=
~YeJ a op/\ ~Yi0V op.

Theorem YiGz input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n tx ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->
YiGx start head cut bs tx msg fence first Live YiGy ->
YiGs start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
refine(YiGu input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
destruct(classic(Yi0V byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl LiveX)as Entry.
destruct(YiGw input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry(Ya1 x a bs tx msg fence first eq_refl owns Rt)Bound Call)
as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(YiGq head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yer u y ev rec(f_equal(@Yy _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.
End QcPn.

Module QcPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY QgA Qh7 QbY Qkb Qs2 QbP Qkt QcPj Qj1 QkC Qba Qi8.
Open Scope N_scope.
Local Opaque evaluate.

Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).

 
Definition child_address(t:S)ev child fresh:=
(Yj t fresh 16=panSem.Word(n2w 2) /\Yj t child 112=Yj t fresh 40) \/
exists cm,Yj t child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\
(Yj t cm 32=panSem.Word(ev+n2w 240)%w \/
exists pm,Yj t ev 112=panSem.Word pm/\Yj t cm 32=Yj t pm 32).

Lemma YiH0(start a u:S)lower ev rec tail root stack:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
qbb a ev rec u \/YUk start a a u ev rec tail lower ->
Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->
(forall child fresh,YaK u child fresh((ev,rec)::tail) ->child_address u ev child fresh) ->
Ynr bs tx msg fence first a ->YoI head bs msg a ->YoI head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(YpO _ _ _ _ _ N))as Links.
assert(More:Yeb a u ev rec ->YiGh head bs msg u((ev,rec)::tail)).
{ intro Obs;exact(YiGn head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out&Obs) &_)|(Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_)].
- pose proof(proj1 Out)as(E&R&_).
apply(YiGm head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(Ypy a u ev rec _ _(proj2(proj2 C))Links Obs))).
- pose proof(Ypy a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaK u child fresh((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(YiGm head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm&Site&Gap& [Mask|(pm&Parent&Copy)])].
+apply YiGi;split;[right;now left|exact(More Obs)].
+apply YiGi;split;[left|exact(More Obs)].
exact(YiGg head u bs msg child cm ev(proj1(proj1(YaM _ _ _ N)))Site Mask Gap).
+exact(YiGk head bs msg u ev rec tail child fresh cm pm(More Obs)Site Parent Copy Gap).
Qed.
End Published.
End QcPo.

Module QcPp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY QgA Qh7 QbY Qkb Qs2 QbP Qkt QcPj Qj1 QkC Qba Qi8.
Open Scope N_scope.
Local Opaque evaluate.

Import QbNb Qbb5 QU Qmh QZ QaJ Qkl QJ QN Qag QcNT QcNS QaF QcPo Qdg.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiH1 {F}(a en:state 64 F)ev:=
exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\
(recipient=(ev+n2w 240)%w \/
exists pm,Yj a ev 112=panSem.Word pm/\Yj a pm 32=panSem.Word recipient).

Import QaR Qae Qap.
Lemma YiH2(head:S)bs tx msg fence first ev:
(exists owns,Y7 head bs tx msg fence first owns) ->
Qap.YH ev ->Yg0D ev(msg+n2w 32)%w.
Proof.
intros(owns&hp&old&fresh&warm&_&_&Max&_&_&_&Size&Room&_)
(Floor&Limit&_).
change(w2n Yz)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->
w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.

Lemma YiH3(head a u:S)bs tx msg fence first ev rec tail root stack child fresh op:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yeb a u ev rec ->Yj u ev 112=Yj a ev 112 ->
Yj u msg 32=Yj a msg 32 ->Ynr bs tx msg fence first a ->
YoI head bs msg a ->YF u child ->
YiAf a u op ->(exists owns,Y7 a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active
(en&mid&ch&cm&At&Run&Exit&Act&Link&Above&Args&Supply) (owns&Rt).
unfold YF in Act;rewrite Active in Act;injection Act as<-.
assert(Bound:forall pm,Yj a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(YiGi head bs msg a ev rec tail)(Targets ev rec tail C)))as
[(q&key&Eq&_&Place&_)|Saved].
- rewrite Parent in Eq;injection Eq as<-;exact Place.
- destruct(YtT a bs tx msg fence first ev rec tail C Old Saved)as(q&key&Eq&_&_&Place).
rewrite Parent in Eq;injection Eq as<-;exact Place. }
assert(Keep:forall z:S,Yeb a z ev rec ->
forall pm,Yj a ev 112=panSem.Word pm ->
(Yj a ev 112=panSem.Word msg ->Yj z msg 32=Yj a msg 32) ->
Yj z pm 32=Yj a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(YgYd _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YiH2 a bs tx msg fence first ev(ex_intro _ owns Rt) (proj1(proj1(YaM _ _ _ N))))as Safe.
destruct(Supply ev rec(proj1 C)(proj1(proj2 C)))as(Watch&ParentSlot&Quiet&Paid).
assert(Actual:YiH1 a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender&recipient&Caller&To&Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm&Parent&Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(YaM _ _ _ N)))as(_&Limit&_).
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

 
Lemma YiH4(head start a u:S)bs tx msg fence first lower ev rec tail root stack op:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
qbb a ev rec u \/YUk start a a u ev rec tail lower/\YiAg a u op ->
Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->
(exists owns,Y7 a bs tx msg fence first owns) ->
Ynr bs tx msg fence first a ->YoI head bs msg a ->YoI head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(YiH0 head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New&_)];auto.
- intros child fresh Next.
destruct Cases as[((Ex&Obs) &_)|(New&Kind)].
+destruct Next as(A&B&Ch).
destruct(proj1 Ex)as(Act&Cur&_).
unfold YF in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(Ypy a u ev rec _ _(proj2(proj2 C))
(proj1(YpO _ _ _ _ _ N))Obs)as Old.
pose proof(Yls _ _ _ _ Old _ Ch)as E.
apply(f_equal(@List.length _))in E;cbn in E;lia.
+specialize(Kind fresh(proj1(proj2 Next))).
destruct(classic(Yj u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(YiH3 head a u bs tx msg fence first ev rec tail root stack child fresh op
C N(proj1 New)Ptr Root Keys Targets(proj1 Next) (proj2(proj2 Kind)NC)Address). }
destruct(proj1 Kind Tag)as(_&ch&cr&m&key&Act&Cur&_&Link&Slot&_).
destruct Next as(A&B&_);unfold YF in Act.
rewrite A in Act;injection Act as<-.
rewrite B in Cur;injection Cur as<-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QcPp.

Module QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qi4 QY Qng Qau Qj8 Qfb Qb3 Qan QaJ QZ Qap QbM Qpz QoC QQ QpA Qnt QdL Qi7 Qab QJ QcKC QWR QaR QN QG Qlx Qnz Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YiH5 input ctxt s0 k a u v ev rec bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
Ymr a v ->eval a Yaq=Some(ValWord(n2w v)) ->
evaluate(YA,a)=(None,u) ->Y8 a ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Y7 a bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ydw a u ev rec/\Yj u ev 112=Yj a ev 112/\Yj u msg 32=Yj a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap
(hp&old&fresh&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_)S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YcD a ev rec L)as Lo.
pose proof(YRP start a M(Yae guestAst _ s0 D)Site)as ReadyK.
split;[exact(proj1(Yi0Z input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(YgFf input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)
as(_&_&Keep).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Y6k a ev rec Fr Gap L)as(C&H&P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in*.
assert(O:w2n x=w2n ev+112)by(unfold x;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(YfY8 input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(YuG a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(YfQ1 input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfQ1 input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+exact(YfPj input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+exact(YfVj input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(YfNq a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(YfPK input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold Ylw;cbn[YQi List.In]in I;lia.
- destruct(Ye4U a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfOx a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+exact(YfOn a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcPq.

Module QcPr.
Import QcPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi4 Qb6 QY Qau Qj8 Qb3 Qan QaJ QaX Qbe Qap Qb4 QaF QbM Qaj QcO QQ QaL QbP Qai Qcz QJ Qac Qag QcK8 QcPn QcPq QkC QcPk Qaa QaR QN QG Qaz Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YiH6 input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop)
(before after:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start cut ->
YC QG.entry_call start cut ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->
(forall x a u ev rec op owns,Live x ->Yl a=Yl x ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->before a op ->~after a op ->
evaluate(YA,a)=(None,u) ->Y8 a ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Y7 a bs tx msg fence first owns ->
Ydw a u ev rec/\Yj u ev 112=Yj a ev 112/\Yj u msg 32=Yj a msg 32) ->
YiGx start head cut bs tx msg fence first Live after ->
YiGx start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns&Rt).
pose proof Bank as(ev&rec&tail&root&stack&LiveX&Nest&_&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl LiveX)as Entry.
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y8 a)by exact(Ymq start x Yca cut M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap
(Ya1 x a bs tx msg fence first eq_refl owns Rt))
as((EndStack&Obs) &Ptr&Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(YiGq head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E&C&_).
unfold YF in Ac,E;rewrite E in Ac;injection Ac as<-;rewrite C in Cur;injection Cur as<-.
pose proof(proj1(Yer u y ev rec(f_equal(@Yy _)End)EndStack))as(A&R&_).
refine(conj A(conj R(conj _ _))).
+intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.

Definition YiH7 {F}(a:state 64 F)(op:word 8):=
YiGy a op/\ ~Ymr a(w2n op).

Theorem YiH8 input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start cut ->
YC QG.entry_call start cut ->
w2n(YE bs)+64<=w2n tx ->w2n YG<=w2n bs ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->
YiGx start head cut bs tx msg fence first Live YiH7 ->
YiGs start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(YiGz input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(YiH6 input ctxt s0 k head cut bs tx msg fence first Live YiGy YiH7 D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
refine(YiH5 input ctxt s0 k a u(w2n op)ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QcPr.

Module QcPs.
Import QcPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfY QiF Qan QaX Qb4 QaF QaL Qai QJ QcK8 Qov Qso QcPn QcPr QkC QaR QN QG Qaz Qlx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Definition YiH9 {F}(a:state 64 F)(op:word 8):=
YiGy a op/\ List.In(w2n op)Yfw.

Lemma YiHA {F}(a:state 64 F)(op:word 8):
YiH7 a op ->
(List.In(w2n op)YgCi ->Yd8 a/\forall ev,YF a ev ->YKj(memory a)ev=true) ->
YiH9 a op.
Proof.
intros(Prev&No)Ranges;split;[exact Prev|].
destruct Prev as(P&Other).
assert(N:~Ykf op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(YgCu a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgCi in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Theorem YiHB input ctxt s0 k head lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
w2n(YE bs)+64<=w2n tx ->w2n YG<=w2n bs ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns) ->
Ykb head lower Live ->
YiGx start head(lower+1)bs tx msg fence first(payment_history Live head)YiH9 ->
YiGs start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(YiH8 input ctxt s0 k head(lower+1)bs tx msg fence first(payment_history Live head)
D At U P Bound Low(fun x H=>Heap x(proj1 H))_).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc&u&byte&Path&Here&Site&Fetch&No&Call&End)].
{ apply Rest;now left. }
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _(conj Call End))))).
apply(YiHA a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YGa start a x(evaluate_decls_functions _ guestAst s0 D)Site eq_refl
(Meter x Past On ltac:(lia) (proj2 Lx)a byte eq_refl Here Fetch(or_introl Range))).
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
Import QbRQ Quq Qjj BBCopy Qdg QY Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QbM QaM QO5 QcO QbB Qa4 QaL Qjo Qai QaE QJ Qe4 QcPH QN QAu QG Qat QpI Qil QnI Qvc QtU Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YiHC input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Core)
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(Yi6c _ _(Yi7y _ _(YiBA _ _(YiBC _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(YiFO input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End QcPt.

Module QcPu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjj BBCopy Qac Qdg QY Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QO5 QcO QbB Qa4 QQ QbT QaL Qjo Qab Qai QaE QJ Qaa QN QAu QG Qat Qav.
Import QcOP QcOR QwE Qk0 QC7 QcNR QcN1 QyR QcLQ QcOV QcOW QcOZ QtX Qkb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YiHD input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YAv start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(YiDF input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(YiDI input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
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
assert(Row:forall anchor,YiAc a u anchor ->Yvu w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAb anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Start:YiDC true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDP true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDS true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(YiDW true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QcPu.

Module QcPv.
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
Import Qid QY QT Qkv QNW Qfb Qb3 Qan QaJ QZ Qap QaF QbM Qaj QwN QEe Qsu QcJu QQ QbT Qab QJ QS8 QUG Qaa QN QG Qaz Qby QcJs Qac Qru.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiHE input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->YwT lower s ev rec ->
(forall h,reached YA s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
YhzR s h ev rec lower watch) ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Low Below Memory Extra.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
pose proof(Yhzd input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
destruct(YT9 s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(Yhz6 YA s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _)Fetch Ms Fr Gap(YcD s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:YhzE s ev rec watch h).
{ split;[exact(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylp input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YCv s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
destruct(YhzS s h z ev rec kb bs lower r watch(or_intror Below)
ltac:(lia)ltac:(lia) (Extra h At E)Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)Live Body Flow ltac:(lia))
as(((Stack&Obs) &Bz) &Slot).
exact(YWZ z ev rec _ _ Below Stack Slot).
Qed.

Theorem YiHF input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n bs ->YwT lower s ev rec ->Yhzf lower s ev rec msg ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e&rr&aa&ak&_&_&_& (E0&_) &L)Sponge Memory Cells.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(Yhzg input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp&_&_&_&_&_&_&_&_&_&Size&First&_).
refine(YiHE input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w
D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(YcD s ev rec St)|].
exact(conj Gap(conj(proj1 St)L)).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import QdH QcJg QeN Qkm Qaq.

Theorem YiHG input ctxt s0 k(s t:S)ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YwT lower s ev rec ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->
forall watch,YB base len watch ->Yhze lower s ev rec watch ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L(X&Rt&All)Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own&Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(YiHE input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch
D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory
(Yhzh input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch
D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(YcD s ev rec St)|exact(conj Gap(conj(proj1 St)L))].
- unfold YB in Cell;lia.
- destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia.
Qed.
End QcPv.

Module Qs6.
Import QlB QcK3 QlZ QcKP QcKx Qkm QeN QcKU QcL0 Q0o Qiv Qct QcLD QcOr QcPB QcPD QcPJ QS8 QcPM QcPL QcPI QcPH QnI Quq QUG QcPP Qt4 QcKz Qb6 Qab QbNb QaR QZ Qae Qag Qkl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qe7 Qjj QfA BBCopy Qdg QY QcPQ Qau Qb3 QaJ Qc4 QaX Qbe Q5g Qb4 QbY QaF Qaj QcO Qkb QbB Qa4 QQ QaL QbP QjZ Qai Qcz QaE Qaf Qao QJ Qac QcPZ Qov Qkt QcK7 Qrt Qso QtJ Qe4 Qua Qmh QcPn QcPj QcPl Qj1 QkC QcPk QcPp QcPs Qaa QN QG Qat Quk Qav.
Import QcPt QcPA QjM QcPu Qk0 QS8 QcPP QdC QaI QaC Qan QcKu QcKe Qef QcKc QcK0 QcPv Qru QcKJ QcNf QcNW Qid Qkz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiHH(head x y:S)bs msg:
Yl y=Yl x ->YoI head bs msg x ->YoI head bs msg y.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(Yip y x _ _ _(eq_sym Mem)Ch)as Sp.
specialize(Keep ev rec tail(conj A(conj B Sp))).
unfold YiGh,YiGf,YsM,Yj;now rewrite Mem.
Qed.

Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).

Definition YiHI rp rs rn ro ra rl rg:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->YoI head bs msg x ->
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
YiGr x y u j pc ->reached driver head YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->YiH9 a op ->
evaluate(YA,a)=(None,u) ->
forall ev rec tail,YaK x ev rec tail ->
(w2n op=85 ->Yi2a a bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail)) /\
(Ycp a bs tx msg fence first((ev,rec)::tail) ->Yhzt a msg((ev,rec)::tail)))).
End Duties.

Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Yam a bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
YlU bs pl rows n bo arr tx log builder msg fence first a/\
YoK a/\Yaw a/\Ybt a log.

Theorem YiHJ input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->YmD start(cut+1) ->YqB start(cut+1) ->
YBk start(cut+1) ->YAv start(cut+1) ->YiBd start(cut+1) ->payment_rejected start(cut+1) ->
Ykb head cut Live ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut+1<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi4 head msg owns) ->
YiHI start head(cut+1)bs tx msg fence first(payment_history Live head)rp rs rn ro ra rl rg ->
Yi17 start head(cut+1)bs rp rs rn ro ra tx rl rg msg fence first
(fun x=>payment_history Live head x/\Ynr bs tx msg fence first x/\YoI head bs msg x) ->
Yi32 start head(cut+1)bs tx msg fence first Live
(fun x=>Ynr bs tx msg fence first x/\YoI head bs msg x) ->
YiGx start head(cut+1)bs tx msg fence first(payment_history(packet_live Live start bs tx msg fence first)head)YiH9.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps
x y j Past On Run Next((Hx&Full&Stack&Own&Order) &Hpx) ((Hy&_) &Hpy)Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(Yi2z Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(Yi2z Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc&u&b&Path&Here&Site&Fetch&WriterTest&Body&Frame)].
{ destruct(YiFj input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)
as(child&rec&parent&prev&rest&Chain&Active&Cur&Obs&Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))].
exact(YiGp head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur
Obs Ptr(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))Keys Targets). }
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
pose proof Path as(NC&Pc&End).
pose proof WriterTest as((No&_) &Writer).
pose proof(YBg(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Arena:Y8 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl
(Yn _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec(or_introl eq_refl))as Packet.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in*;lia).
destruct(RootAt x Past On TimeX(proj1 Lx)a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x(proj1 Lx))as(owns&RuntimeAtX&RootQuery).
assert(Watch:YNI a(w2n b) ->
qbb a ev rec u/\(~List.In(w2n b)YmX ->Yj u ev 112=Yj a ev 112)).
{ intro Light;exact(YiGO input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:YNI a(w2n b) \/(~YNI a(w2n b) /\List.In(w2n b)YnS)).
{ destruct(classic(YNI a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)YnS))as[I|Not];[exact I|].
destruct(YiGE a _ Writer Heavy Not)as(Range&Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(YGa start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror Range)))). }
assert(Fields:Yj u ev 112=Yj x ev 112/\Yj u msg 32=Yj x msg 32).
{ destruct(classic(List.In(w2n b)YmX))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)
as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
assert(Fa:eval a Yaq=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(YiFi input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer&Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec(w2n b)60)as[CopyOp|OtherCopy].
{ assert(Copy:Yd8 a).
{ exact(proj1(YGa start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_introl CopyOp))))). }
assert(Fa:eval a Yaq=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(YiBZ input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec(w2n b)84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a Yaq=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(Yia start x bs tx msg fence first Full Stack Own)as(Resv&_).
assert(Ra:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg&Rt&All).
exists reg;split;[exact(Ya1 x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX(conj Lx(conj Keys Targets))a u eq_refl Site Fa Body
ltac:(rewrite End in Cut;exact Cut)ev rec tail Chain Ra)as(Cache&_).
pose proof ActWarm as(e&r&aa&ak&_&_&_&Link).
pose proof(proj1(proj1 Link))as Event;unfold YF in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as<-.
destruct(Yi2j input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak
D Site(proj2 Link)Cache)as(Head&CacheGap).
exact(Yi0w input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut)Head CacheGap). }
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(Yt7 head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yt8 head bs msg x ev rec tail Targets Chain Missing). }
pose proof(YpS bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YVJ x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)
as(_&Links&W1&W2).
pose proof(Yk5 input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first
D Site(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec(w2n b)85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2C input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive
(YfT bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(Yi2d input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks
(YfT bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(YiHF input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm FloorR Cells
(Yhzm input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (Yi22 input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (Yi2B start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(YiFd input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(YiFZ input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(YiFS input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(YiFN msg 32 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(Ya1 x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(YiFD input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:Yhyu a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:YiFA a(w2n b)ev lower msg).
{ refine(YiFE input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(YfT bs tx msg fence first x a ev eq_refl Target)Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch
ValueCall ev rec Entry Fr Gap)
as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:YiFe a(w2n b)ev rec msg).
{ intros h AtH En.
exact(YiFH input ctxt s0 k lower a u h(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut)ValueCall
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(YfT bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(YiFC input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(YfT bs tx msg fence first x a ev eq_refl Target)Root
(YiFV input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(YiFb input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(YiFf input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec(w2n b)255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yaq=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:Yi3Z a ev msg).
{ destruct Fields255 as(rt&stk&rest&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&c&d&Bal&_).
exact(Yi2p x a ev msg rec eq_refl Packet
(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(Yi3a input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut)CallLayout Links
(YfT bs tx msg fence first x a ev eq_refl Target)Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold YNI,YnS in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(YiE5 input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena
bs rp rs rn ro ra tx rl rg msg fence first ActWarm(proj1(proj2(proj2 CallLayout)))
(YfT bs tx msg fence first x a ev eq_refl Target)Links Jname FloorR). }
exact(YiBI input ctxt s0 k lower a u ev rec(w2n b)bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a Yaq=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(Yhz8 input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first(msg+n2w 32)%w
D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap(or_intror eq_refl)). }
destruct Classify as[Light|(_&LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(YiHC input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+exact(YiFD input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112(or_introl(conj eq_refl eq_refl))).
+refine(YiHD input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold YnS in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:Yd8 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(YGa start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in*;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(Yi2n start a u ev rec l(w2n b)bs tx msg fence first owns M Site Range Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Buf Arena Copy Body
(Ya1 x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer&Field).
exact(conj Pointer(Field(Yi2o x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr&Msg).
split;[|unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact Msg].
apply(YiHH head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->YoI head bs msg u).
{ intros((Out&Obs) &_).
refine(YiGq head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold YF in Ap,E;rewrite E in Ap;injection Ap as<-.
rewrite Cur in Cr;injection Cr as<-;pose proof(proj1 Out)as(Et&Rt&_).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy&I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(YiEw a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec Entry Buf Fr Gap). }
refine(YiH4 head start a u bs tx msg fence first lower ev rec tail root stack(w2n b)
(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill)))Nest _ Ptr Msg _
(Yi0L x a bs tx msg fence first eq_refl Keys)(YiHH head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns(Ya1 x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yd8(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YNI;do 7 right;left;exact(conj(eq_sym Q)C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y9o(w2n fp)(globals(Ybm(Ya5(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybm(Ya5(dec_clock x))pc)p s ->
YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6P start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6W _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End Qs6.

Module QtQ.
Import QcK3 QbEa QcM Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhF Qb6 Qdg QrP QaJ Qbe QbY QbB Qa4 QaL QJ Qac Qfy Qkt Qiv Qso QcKP QcKv Qs6 QcPl QkC QcKu QeN Qaa QaI QG QcL.
Open Scope N_scope.
Import ListNotations.

Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).

 
Definition YiHK(a:state 64 F)frames(byte:N) :=
(exists ws item,YbU a bs ws item/\sourceBase<=w2n ws/\Ycd a ws bs/\
(byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner/\
Ybw a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/
((byte=84 ->YkB a bs pl rows n bo arr tx log builder msg fence first/\Yi15 a frames) /\
(byte=85 ->Yi2a a bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first frames) /\
(Ycp a bs tx msg fence first frames ->Yhzt a msg frames))).

Definition YiHL:=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->
Live x ->live_history Live head x ->Ynr bs tx msg fence first x ->YoI head bs msg x ->
forall a u byte,Yl a=Yl x ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w byte)) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,YaK x ev rec tail ->
((byte=84/\Ycp a bs tx msg fence first((ev,rec)::tail)) \/
(byte=85/\exists y j pc,YiGr x y u j pc/\YbR start x/\
live_history Live head x/\Yao Yar y=true/\Live y)) ->
YiHK a((ev,rec)::tail)byte.

Lemma YiHM:
reached QG.entry_call start driver head ->w2n bs<=w2n log ->
(forall x,Live x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->
YiHL ->
Yi17 start head lower bs pl rows n bo arr tx log builder msg fence first
(fun x=>payment_history Live head x/\Ynr bs tx msg fence first x/\YoI head bs msg x) /\
YiHI start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time((L&H) &Keys&Targets)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain
(or_introl(conj eq_refl R)))as[(ws&item&W&B&P&_)|(Read&_)].
+refine(Yi2h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(Ya1 x a bs tx msg fence first Eq _(Tables x L)).
+exact(Read eq_refl).
- intros x y j Past On Run Next(L&H) (Ly&_)Cut Work Bank Keys Targets
pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_&_&End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia)L H Keys Targets a u 85 eq_refl
(Qaa.Yn _ _ _ _ _ _ At Here)Fa Body Bound ev rec tail Chain
(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc
(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws&item&W&B&P&Rows)|(_&Store)].
+destruct(Rows eq_refl)as(floor&kb&address&lo&inner&OK&Facts).
split;[exact(Yi2g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(write_guard a bs tx msg fence first((ev,rec)::tail))W B P Gap Facts OK)|].
intros ReservedAt w q(hp&_&_&_&_&Cache)p r I base len Rel d size Seg _.
pose proof(proj2(Yi2h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P
(Ya1 x a bs tx msg fence first eq_refl _(Tables x L))ReservedAt))as Apart.
exact(Apart hp w q(cache_transfer a(Yl a)hp w q eq_refl eq_refl eq_refl Cache)
base len d size(ex_intro _ p(ex_intro _ r(conj I Rel)))Seg).
+exact(Store eq_refl).
Qed.
End Storage.
End QtQ.

Module QcPw.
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
Import Ql7 QcM Qjg QhF QfJ QbEj QNG QbEa Qxs QrP QtN QaC Qac Qb9 QtQ Qfy QcKT QcK3 QcKu QeN Qfi Qaq Qas Qad.
Open Scope N_scope.
Import ListNotations.

Lemma YiHN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:
YkB s bs pl rows n bo arr tx log builder msg fence first ->
(forall ws item,YaC s ws item ->forall c k,YZ item c k ->YU log YJ c k) ->
(Ycp s bs tx msg fence first frames ->Yhzt s msg frames) ->
(byte=84 ->Ycp s bs tx msg fence first frames) ->
(byte=85 ->exists floor kb address lo,w2n log<=lo/\
(exists inner,Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner/\
(forall q,List.In q inner ->lo<=w2n(Yx q)) /\
write_guard s bs tx msg fence first frames address inner/\
forall ws item,YaC s ws item ->forall r,List.In r inner ->
forall b len c k,YZ item b len ->YZ r c k ->
lo<w2n b+len ->YU b len c k)) ->
YiHK bs pl rows n bo arr tx log builder msg fence first s frames byte.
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
{ refine(Ya7 s h top q item
(conj B(conj V(conj Str(YJg _ _ _ _ _ _ T))))
(conj B'(conj V'(conj Str'(YJg _ _ _ _ _ _ T'))))_).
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
pose proof(YtS s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases(w2n b+len)lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.

 



 
End QcPw.

Module QZH.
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
Import QcM QbR7 Qar QK4 Qxs QrP QbQA QtN QaC Qb4C QtQ Qfy QcK3 Q5n QcPw QcKv QeN Qkm QaI Qaq Qas Qad.
Open Scope N_scope.
Import ListNotations.

 



 
Definition YiHO {F}(s:state 64 F)prior(region:word 64->N->Prop):=
forall hp q,Yo s hp ->Ybe s hp q ->
Yf1 prior(Yx q) ->
Yav region q.

Definition YiHP {F}(s:state 64 F) (frames:list(word 64*word 64))bs tx msg fence first lo b len:=
(Ycp s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\Yev s p b len) \/
(lo<w2n b+len/\exists ws item,YaC s ws item/\YZ item b len).

Lemma Y9u {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo prior:
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YQP lo prior ->
exists inner,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner/\
(forall q,List.In q inner ->Yf1 prior(Yx q)).
Proof.
intros(rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv)Floor.
destruct(Yg7a prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YwK s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.

Theorem YiHQ {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first byte:
YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall ws item,YaC s ws item ->forall c k,YZ item c k ->YU log YJ c k) ->
(Ycp s bs tx msg fence first frames ->Yhzt s msg frames) ->
(byte=84 ->Ycp s bs tx msg fence first frames) ->
(byte=85 ->exists address lo prior,w2n log<=lo/\
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YQP lo prior/\
YiHO s prior(YiHP s frames bs tx msg fence first lo)) ->
YiHK bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(YiHN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address&lo&prior&Low&Live&Floor&Gap).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _(Reg q I))|]].
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
assert(Clear:forall q,List.In q inner ->Yav(YiHP s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m(-> & ->)Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.

Lemma YiHR {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf address msg fence first lo prior:
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YQP lo prior ->
Ycp s bs tx msg fence first frames ->
YiHO s prior(YiHP s frames bs tx msg fence first lo) ->
YQN s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
refine(Yi2f s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
intros q I b len c k Rel Seg.
exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k(or_introl(conj R Rel))Seg).
Qed.
End QZH.

Module QcPx.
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
Import Qmw Qyn QbRz QbR7 Qkm QY QgA Qh7 QnZ QZ QfN QbY QaF QbP QwG Qcg Q7N Qpu QlZ QHC QaR QN Qba Qi8 Qad QoN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Definition pop_origin(u t:S)parent(hp:word 64):Prop:=
(forall b len,Yev t parent b len ->Yev u parent b len \/w2n hp<=w2n b) /\
exists l,Yj u parent 88=panSem.Word l/\Yj t parent 88=panSem.Word l/\
forall top,Yo t top ->YgEN u t l(w2n hp)top.



 
Definition YiHS(s t:S)ev bs tx msg fence first:=
forall owns,Y7 s bs tx msg fence first owns ->
YMz s owns ->
exists more,Y7 t bs tx msg fence first more/\
(forall b len,owns b len ->more b len) /\
(forall b len,YcI t ev b len ->~YcI s ev b len ->more b len).

Lemma YiHT(s t:S)child top ev rec tail root stack bs tx msg fence first hp stop:
YaK s child top((ev,rec)::tail) ->
nested_frames root stack((child,top)::(ev,rec)::tail) ->
Yt5 s child top((ev,rec)::tail) ->
Yr5 s msg ->YrT s bs tx msg fence first ->Yt6 s ->
Yo s hp ->Yo t stop ->Ya3 t ev rec ->Yeb s t ev rec ->
pop_origin s t ev hp ->YiHS s t ev bs tx msg fence first ->
Yr5 t msg/\YrT t bs tx msg fence first/\Yt6 t.
Proof.
intros Current Nested(_&All&_)Floor(owns&Reg&Seg)Old Ptr Stop(Et&Ct&_)Obs Origin Move.
destruct(Move owns Reg Seg)as(more&New&Sub&Add).
destruct Reg as(h&_&_&_&H&_&_&_&_&_&Room&Limit&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Advance:forall b len,YcI t ev b len ->YcI s ev b len \/w2n hp<=w2n b).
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
assert(Full:Yyw s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Ypy s t ev rec _ _ C
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypg s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,YaK t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YF in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcI t p b len ->YcI s p b len).
{ intros p r I;destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1u s t ev p r High Fr Above(Full p r I)). }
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
*injection Pair as<- <-;destruct(classic(YcI s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec(or_intror(or_introl eq_refl))b len A)).
-- exact(Add b len Item Fresh).
*exact(Sub b len(Seg child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item))).
+intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
*intros v d V D Cap;rewrite End in V;injection V as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d Slot D0 C0)|lia].
*split.
-- refine(Yi1R s t tail Prior _ Back).
intros p r I;destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1S s t ev p r High Fr Above(Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r(or_intror(or_intror I))a n Back));lia.
Qed.
End Cleanup.
End QcPx.

Module QcPy.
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
Import Qbwq Qbwe Qb6 Qbwp Qbwg Q99 QY QU Qm0 QZ Qap QfN Qn5 QRG QQ QUL QcPx QeN Qkm QN Qb9g Qad QsJ QnZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition YiHU {F}(x y:state 64 F)ev:=
Yj y ev 136=Yj x ev 136/\Yj y ev 88=Yj x ev 88/\
(forall tab,Yj y ev 136=panSem.Word tab ->forall i,i<=80 ->Yj y tab i=Yj x tab i) /\
(forall l,Yj y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yj y l i=Yj x l i).

Lemma YiHV {F}(x y:state 64 F)ev rec:
Yct x ev rec ->
(forall q,Yec x ev q ->memory y q=memory x q) ->
YiHU x y ev.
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

Lemma YiHW {F}(x y:state 64 F)ev:
YiHU x y ev ->
forall b len,Yev y ev b len ->Yev x ev b len.
Proof.
intros(Pub&_&Copy&_)b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite(Copy d S0)in K,N,O,C by lia.
exists d,k,n,o,c;rewrite<-Pub;auto 8.
Qed.

Lemma YiHX {F}(x y:state 64 F)ev:
YiHU x y ev ->
(forall b len,YcI y ev b len ->YcI x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_&Slot&_&Copy).
assert(Log:forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite<-Slot,<-(Copy v S0 0),<-(Copy v S0 16)by auto;auto. }
split;[|exact Log].
intros b len[I|(v&c&S0&D&Size&More)].
- left;exact(YiHW x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.

Lemma YiHY(s u z t:T)ev rec(hp h endhp:word 64)bs tx msg fence first:
YH ev ->Yct u ev rec ->Yct t ev rec ->
YiHU s u ev ->
YiHU z t ev ->
Yo z endhp ->w2n hp<=w2n h ->
(forall top,Yo t top ->w2n endhp<=w2n top) ->
YhIT u z ev h ->YhIk u z bs tx msg fence first ev ->
Yb6 z t bs tx msg fence first ->
pop_origin s t ev hp/\YhIk s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow(Del&v&Open&Close&Vec)Add Pass.
destruct(YiHX s u ev Prefix)as(Past&Pre).
destruct(YiHX z t ev Suffix)as(Back&Post).
split.
- split.
+intros b len D.
destruct(Del b len(YiHW z t ev Suffix b len D))as[Old|New].
*left;exact(YiHW s u ev Prefix b len Old).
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
destruct(YhIl u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+left;exact(Past b len Old).
+now right.
Qed.

Lemma YiHZ(s t:T)ev rec hp bs tx msg fence first:
YH ev ->Yct t ev rec ->
YiHU s t ev ->
pop_origin s t ev hp/\YhIk s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(YiHX s t ev Same)as(Back&Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(YiHW s t ev Same b len A)|].
destruct Packet as(_&_&_&_&_&_&_&_&_&_& (q&d&n&c&P& (D&_&C) &_) &_).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.

Theorem YiHa(s u z t:T)child parent previous bs pl rows n bo arr tx log builder msg fence first frames(hp:word 64):
Ycp u bs tx msg fence first frames ->List.In(parent,previous)frames ->Yct u parent previous ->
mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
evaluate(Ydd,u)=(None,z) ->
Yct t parent previous ->
YiHU s u parent ->
YiHU z t parent ->
(forall h,Yo u h ->w2n hp<=w2n h) ->
(forall endhp top,Yo z endhp ->Yo t top ->w2n endhp<=w2n top) ->
Yb6 z t bs tx msg fence first ->
pop_origin s t parent hp/\YhIk s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf8M u z h M Ptr Al Limit Run)as(top&P&A&Span).
exact(YiHY s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix
P(Low h Ptr) (fun last=>Grow top last P)
(YhIj u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run)
(YhIm u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run)Pass).
Qed.
End QcPy.

Module QcPz.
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
Import QkP Qbwq Qb6 QHg QbiE QY QU Qm0 QnZ Qap QfN QbY Qn5 QRG QQ QlZ QcPx QcPy QHC QeN QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YiHb(s u:T)child top parent prev rest bs tx msg fence first:
YaK s child top((parent,prev)::rest) ->
Yr5 s msg ->YrT s bs tx msg fence first ->
YH parent ->Yct u parent prev ->
YiHU s u parent ->
YeP s u bs tx msg fence first ->
Ycp u bs tx msg fence first[(parent,prev)] /\
YjH u bs tx msg fence first parent.
Proof.
intros C Floor(owns&R&Seg)Fr Full Same Pass.
destruct(Pass owns R)as(more&Ru&Sub).
destruct(YiHX s u parent Same)as(Back&_).
assert(Both:forall b len,YcI u parent b len ->more b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)|
exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:YcI u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists more;auto].
Qed.

Theorem YiHc(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
YaK s child top((parent,prev)::rest) ->
Yr5 s msg ->YrT s bs tx msg fence first ->
YH parent ->w2n child+280<=w2n parent ->
Yct u parent prev ->Yct t parent prev ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ydd,u)=(None,z) ->
YiHU s u parent ->
YiHU z t parent ->
(forall hp h,Yo s hp ->Yo u h ->w2n hp<=w2n h) ->
(forall endhp stop,Yo z endhp ->Yo t stop ->w2n endhp<=w2n stop) ->
YeP s u bs tx msg fence first ->Yb6 z t bs tx msg fence first ->
YeP s t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj z msg i=Yj u msg i) /\
(forall hp,Yo s hp ->pop_origin s t parent hp) /\
YhIk s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(YiHb s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain&LogSpace).
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(Yg0l u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)
as(Logs&Base).
destruct(Ygr4 u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]
Chain(or_introl eq_refl)Full M Fr Gap Ch I Logs Base Run)as(Move&Words).
split.
- intros owns R;destruct(Pass owns R)as(more&U&Sub).
exists more;exact(conj(End more(Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,Yo s hp ->pop_origin s t parent hp/\YhIk s t bs tx msg fence first parent).
{ intros hp P;exact(YiHa s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]hp
Chain(or_introl eq_refl)Full M Fr Gap Ch(proj1(proj1 I))I Logs Base Run Next Prefix Suffix
(fun p=>Low hp p P)Grow End). }
destruct Own as(_& (hp&_&_&_&P&_) &_).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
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
Import SourceSemantics Parameters.
Import HostMemory.
Import QkP Qbjb QbvX QnZ QfN QbY Qzg Qpu QcPx QaR QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Lemma YiHd {F}(s t:state 64 F)ev rec bs tx msg fence first hp stop:
Yct s ev rec ->Yct t ev rec ->Yo t stop ->Yi1O s ev ->
pop_origin s t ev hp ->
YeP s t bs tx msg fence first ->
(forall b len,YcI t ev b len ->24<=len ->
YcI s ev b len \/
(w2n msg+176<=w2n b/\exists owns,Y7 t bs tx msg fence first owns/\owns b len)) ->
YiHS s t ev bs tx msg fence first.
Proof.
intros(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_) (tab&k&n&o&c&z&w&Pub&Ready&_)Ptr Big
(_&l&Pre&Post&Vec)Pass Growth owns R Seg.
destruct(Pass owns R)as(more&T&Sub).
exists(fun b len=>more b len \/(YcI t ev b len/\~YcI s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(Ygt6 t bs tx msg fence first more _ T _).
intros b len[I|(A&New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v&cap&Slot&Data&Size&Small&Low& ->)].
- exact(proj1(YhGN t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D&C)|(_&_&_& [Min|One])].
+exfalso;apply New;right;exists l,cap;auto 8.
+lia.
+rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_&Back)];[contradiction|exact Back].
Qed.
End QcQ0.

Module QcQ1.
Import QlB QcP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA QRN Qyn QkP Qbwq Qbv6 Qbyx QbvY Qbyz Qdg QY Qau QgA Qh7 QZ Qc4 QaX Qbe Qap QfN QbY Qaj QcO QbB Qa4 QQ QaL QbP Qab Qzg Qai Qcg QJ Qpu QlZ QcQ0 QcPx QHC Qkm Qqe Qaa QN QG Qi8 Qad QoN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiHe(y:T)frames:
packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec]tail IH];[exact(fun h=>h)|].
intros(_&Old&High);exact(conj(IH Old)High).
Qed.

Definition YiHf(x y:T)bs tx msg fence first parent prev(rest:list(word 64*word 64)):=
Yct y parent prev/\
(forall p r,List.In(p,r)rest ->YhM6 x y p) /\

YeP x y bs tx msg fence first/\
(forall hp,Yo x hp ->pop_origin x y parent hp) /\
YhIk x y bs tx msg fence first parent.

Lemma YiHg input ctxt s0 k cut head bs tx msg fence first(x y:T)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->YbR start x ->YbS(dec_clock x)y j ->
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
Yj y msg 32=Yj x msg 32/\YiHf x y bs tx msg fence first parent prev rest) ->
Yj y msg 32=Yj x msg 32/\Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya3 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(Target&Parent&Keep&Pass&Origin&New).
split;[exact Target|].
pose proof Own as(_& (hp&_&_&_&Hp&_) &_).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old&_&Packet&_) & (l&Place&Slot) &_).
assert(Placed:YCn y parent prev l/\Yj y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+rewrite<-B;unfold Yj;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+rewrite<-Size;unfold Yj;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_&v&Open&Close&_);rewrite Slot in Open;injection Open as<-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Ct:YaK y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(Ypy x y parent prev _ _ More(proj1(YpO _ _ _ _ _ Sub))Obs). }
pose proof Own as(owns&R&_).
destruct(Pass owns R)as(_& (stop&_&_&_&Stop&_) &_).
destruct(Order child rec _ C)as(_& (Big&_) &_).
pose proof(YiHd x y parent prev bs tx msg fence first hp stop
(proj1(proj2 Packet)parent prev(or_introl eq_refl))Parent Stop Big Origin Pass New)as Move.
pose proof(YiHT x y child rec parent prev rest root _ bs tx msg fence first hp stop
C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M
(Yn _ _ _ _ _ _ H(Yck head x Pre))).
assert(Tail:Yyw y rest).
{ refine(YfAQ x y root stack0 parent prev rest hp Sub
(fun p r I=>proj1(proj2 Packet)p r(or_intror I))Hp
(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YU5 YV(dec_clock x)y low _(proj1 Mx)_ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite Yq in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(YiHe y _(proj2(proj2 Post)parent prev rest Ct))as Ord.
pose proof(YhGO y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(YhM4 start x y(cut+1)child rec parent prev rest M(Yae _ _ _ D)
U P ltac:(lia)ltac:(lia)Full C Obs St R9(conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End QcQ1.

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
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QkP QcPy QHg QbzE Qbal QU Qm0 Qap QfN QbY Qn5 QRG QQ Qpu QlZ QcPz QHC Qkm QN Qaq Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YiHh(s u z:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
YaK s child top((parent,prev)::rest) ->
Yr5 s msg ->YrT s bs tx msg fence first ->Yt6 s ->
YH parent ->w2n child+280<=w2n parent ->
Yct u parent prev ->mapped u ->Ya u(strlit "child")child ->
Yed u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ydd,u)=(None,z) ->
YiHU s u parent ->
YeP s u bs tx msg fence first ->
Yct z parent prev/\
(forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->
forall q,YB b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(YiHb s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain&Logs).
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
split;[exact(YhMb u z parent prev h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(Yg0l u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)Logs)
as(Log&Base).
destruct(Order child top _ C)as(_& (_&_&Earlier) &_).
destruct(Own)as(owns&R&Seg).
destruct(Pass owns R)as(more&Ru&Sub).
destruct Ru as(h' &_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
intros p r Old b len Part q Cell.
refine(YgXj u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]
Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run q(or_intror _)).
pose proof(Seg child top _ C p r(or_intror(or_intror Old))b len(or_introl Part))as A.
destruct(Fit b len(Sub b len A))as(_&_&Roof).
unfold YB in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(YiHX s u parent Prefix)a size Item)as Back.
pose proof(Earlier a size Back p r Old b len(or_introl Part));lia.
Qed.
End QcQ2.

Module QcQ3.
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
Import QkP Qb6 QU Qm0 Qap QfN QbY Qn5 QRG QQ QsJ Qpu QlZ QcPz QcQ1 QcQ2 QcPy QHC QaS Qkm QN Qaq Qb9g Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition YR8 {F}(s u z:state 64 F)parent(rest:list(word 64*word 64)):=
memaddrs z=memaddrs u/\
(forall low,YaJ low(globals u) ->YaJ low(globals z)) /\
(forall p,Yec u parent p ->memory z p=memory u p) /\
(forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->
forall q,YB b len q ->memory z q=memory u q).

Definition YiHi {F}(s t:state 64 F)child parent prev rest bs tx msg fence first:=
(YR8 s s t parent rest/\YeP s t bs tx msg fence first) \/
exists u z pl rows n bo arr log builder,
mapped u/\Ya u(strlit "child")child/\
Yed u parent prev bs pl rows n bo arr tx log builder msg fence first/\
evaluate(Ydd,u)=(None,z) /\
YR8 s s u parent rest/\YR8 s z t parent rest/\
YeP s u bs tx msg fence first/\Yb6 z t bs tx msg fence first.

Lemma YiHj(s u z:T)parent rest:
YR8 s u z parent rest ->
forall h k,Yo u h ->w2n h<=w2n Yz ->Yo z k ->w2n h<=w2n k.
Proof.
intros(_&Grow&_)h k H Lim K.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Lim))))as(t&P&L&_).
unfold Yo in K;rewrite K in P;injection P as<-;exact L.
Qed.

Lemma YiHk(s t:T)parent prev rest bs tx msg fence first:
YH parent ->Yct s parent prev ->
YR8 s s t parent rest ->YeP s t bs tx msg fence first ->
YiHf s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before(D&Grow&Words&Park)Pass.
pose proof(YiHV s t parent prev Before Words)as Band.
pose proof(Ynl s t parent prev Before D Grow Words)as After.
refine(conj After(conj(fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(YiHZ s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(YiHZ s t parent prev(n2w 0)bs tx msg fence first Fr After Band)).
Qed.

Lemma YiHl(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
YaK s child top((parent,prev)::rest) ->
Yr5 s msg ->YrT s bs tx msg fence first ->Yt6 s ->
YH parent ->w2n child+280<=w2n parent ->
Yct s parent prev ->mapped u ->Ya u(strlit "child")child ->
Yed u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ydd,u)=(None,z) ->
YR8 s s u parent rest ->YR8 s z t parent rest ->
YeP s u bs tx msg fence first ->Yb6 z t bs tx msg fence first ->
YiHf s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D&G&Keep&Park).
pose proof Last as(D' &G' &Keep' &Park').
pose proof(YiHV s u parent prev Before Keep)as Prefix.
pose proof(Ynl s u parent prev Before D G Keep)as Full.
destruct(YiHh s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged&Protected).
pose proof(YiHV z t parent prev Merged Keep')as Suffix.
pose proof(Ynl z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,Yo s hp ->Yo u h ->w2n hp<=w2n h).
{ destruct Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
intros x h H K;unfold Yo in H;rewrite Ptr in H;injection H as<-.
exact(YiHj s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,Yo z h ->Yo t stop ->w2n h<=w2n stop).
{ destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
destruct(Yf8M u z hp M Ptr Al Limit Run)as(h&P&_&_&Hi).
intros k stop H T0;unfold Yo in H;rewrite P in H;injection H as<-.
exact(YiHj s z t parent rest Last h stop P Hi T0). }
destruct(YiHc s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move&_&Origin&Add).
refine(conj After(conj _(conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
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
Import QGK QkP Qb4H Qb6 Qqp Qbyz QY QZ Qap QfN QbY Qzg QiP Q48 QlZ QcQ3 QHC QeN Qkm QN Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiHm(s u z:T)parent prev rest:
Yct s parent prev ->YR8 s s u parent rest ->
(forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->Yev u p b len) ->
YR8 u u z parent rest ->YR8 s s z parent rest.
Proof.
intros P(D&Grow&Keep&Park)Lift(Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y5G u s parent prev q(Ynl s u parent prev P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y5G s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len(Lift p r Old b len Part)q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition pop_transfer {F}(en mid:state 64 F)parent prev rest bs tx msg fence first:=
Yct en parent prev/\YR8 en en mid parent rest/\
YeP en mid bs tx msg fence first/\
forall p q,List.In(p,q)rest ->forall b len,Yev en p b len ->Yev mid p b len.

Lemma YiHn(en mid t:T)child parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
YiHi mid t child parent prev rest bs tx msg fence first ->
YiHi en t child parent prev rest bs tx msg fence first.
Proof.
intros(F&First&Pass&Lift)[(Span&Rest)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Span& (D&G&W&Park) &R&End)].
- left;exact(conj(YiHm en mid t parent prev rest F First Lift Span)
(Yp1 en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(YiHm en mid u parent prev rest F First Lift Span)
(conj _(conj(Yp1 en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.

Lemma YiHo(s u:T)parent prev rest bs tx msg fence first:
YH parent ->scratchStart<=w2n prev ->
Yct s parent prev ->Yyw s rest ->
(forall p r,List.In(p,r)rest ->YH p) ->
Yj4 s u ->Yb6 s u bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YhM6 s u p) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames(High&_&D&Grow)Pass Park.
change(w2n Yz)with scratchStart in High.
assert(Span:YR8 s s u parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(YeK s parent prev Full)as Pair.
destruct(YfA8 s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YJo s parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,Yev s p b len ->Yev u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P&Roof&_).
destruct(Older p r I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj u p 136=Yj s p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YBJ u s p tab b len(eq_trans Slot Pub) (eq_sym Slot)_ A).
intros i[<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:YeP s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.

Lemma YiHp(start s u:T)child rec parent prev rest bs tx msg fence first log:
YaK s child rec((parent,prev)::rest) ->
Yuw start s ->YrT s bs tx msg fence first ->
YH parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->YH p) ->
Yj4 s u ->Yb6 s u bs tx msg fence first ->
YIr s u log ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev s p b len ->
YetV s log b len) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head(owns&R&Seg)Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiHo s u parent prev rest bs tx msg fence first Fr Low
(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)))as(Base&Size&Roof).
assert(Bound:forall hp,Yo s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yo in H;rewrite Ptr in H;injection H as<-;exact Roof. }
exact(proj2(Journal b len(fun _=>False)Base Size Bound(Clear p r Old b len Part))).
Qed.
End QcQ4.

Module QcQ5.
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

Import Qb6 QbR QhB Qah QeZ Qd3 Qf4 QbF Qap QaF QQ Qcg Qac QaS Qoy QmS QN Qgy Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiHq {F}(s t:state 64 F)ev rec:=
memaddrs t=memaddrs s/\
(forall low,YaJ low(globals s) ->YaJ low(globals t)) /\
(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
(forall a,YeC ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb6 s t bs tx msg fence first.

Lemma YiHr {F}(s t:state 64 F)ev rec:
mapped s ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 t ev rec ->
evaluate(Yw5,s)=(None,t) ->YiHq s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(YbC _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ymy,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).

destruct(YnI en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).

destruct(Ytt en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low(hp&Ptr&Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(YiS s(set_locals(locals s)u)_ _ _ _ _ _ Rt D Byte Keys(fun a B=>Words a ltac:(lia))).
Qed.

Lemma YiHs {F}(x y:state 64 F)ev rec:
Yl y=Yl x ->YiHq x y ev rec.
Proof.
intros Eq;refine(conj(f_equal(@memaddrs 64 F)Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal(@globals 64 F)Eq:globals y=globals x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- intros;apply Ya1;exact Eq.
Qed.

Lemma YiHt {F}(x y z:state 64 F)ev rec:
YiHq x y ev rec ->YiHq y z ev rec ->YiHq x z ev rec.
Proof.
intros(D&G&W&H&R)(D' &G' &W' &H' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans(W' a B)(W a B))(conj(fun a B=>eq_trans(H' a B)(H a B))_)))).
intros bs tx msg fence first;apply(YeL x y z);auto.
Qed.

Lemma YiHu {F}(z y:state 64 F)ev rec:
mapped z ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl y=Yl u) ->
YiHq z y ev rec.
Proof.
intros M Fr Low Gap St[Eq|(h&u&H&Run&Y)].
- exact(YiHs z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya3 u ev rec)by(change(Ya3(Yl u)ev rec);now rewrite<-Y).
exact(YiHt z h y ev rec(YiHs z h ev rec H)
(YiHt h u y ev rec(YiHr h u ev rec Mh Fr Low Gap Su Run)
(YiHs u y ev rec Y))).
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
Import Parameters.

Import SourceSemantics.

Import Qb6 Q5m Qap QcQ5 QaS QoA QmS QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition pop_word(ev rec a:word 64):=
w2n a+8<=scratchStart \/
(w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.

Definition pop_tail {F}(s t:state 64 F)ev rec:=
memaddrs t=memaddrs s/\
(forall low,YaJ low(globals s) ->YaJ low(globals t)) /\
(forall a,pop_word ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb6 s t bs tx msg fence first.

Lemma YiHv {F}(s t:state 64 F)ev rec:
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
YiHq s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap(D&G&Heap&Keep&R).
refine(conj D(conj G(conj _ R))).
intros a[B|H];[apply Heap;lia|exact(Keep a(proj1(proj2(YfNZ ev rec a Fr Low Gap H))))].
Qed.

Lemma YiHw {F}(x y z:state 64 F)ev rec:
pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D&G&W&R)(D' &G' &W' &R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans(W' a B)(W a B))_))).
intros bs tx msg fence first;apply(YeL x y z);auto.
Qed.

Lemma YiHx {F}(s t:state 64 F)ev rec:
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low(hp&Ptr&Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(YiS s t _ _ _ _ _ _ Rt D B K(fun a A=>W a(or_introl A))).
Qed.
End QcQ6.

Module QcQ7.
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
Import Qb6 QPb QY QyU QTp QBj QZ Qap QakE QakF QfN QaF QQ QTG Qu1 QRK QcQ3 QcQ6 QaS Qkm QN Qaq Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Definition YiHy {F}(s t:state 64 F)ev rec:=
memaddrs t=memaddrs s/\
(forall low,YaJ low(globals s) ->YaJ low(globals t)) /\
(forall a,pop_word ev rec a ->
(YaJ(w2n a+8)(globals s) \/scratchStart<=w2n a) ->
memory t a=memory s a) /\
forall bs tx msg fence first,Yb6 s t bs tx msg fence first.

Lemma YiHz {F}(s t:state 64 F)ev rec:
pop_tail s t ev rec ->YiHy s t ev rec.
Proof. intros(D&G&W&P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.




Lemma YiI0 ev rec a i:
YH ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros(Lo&Hi&_)Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_&Small&_)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.

Lemma YiI1 {F}(s t:state 64 F)ev rec r:
code s=Yi ->YF s ev ->YH ev ->
evaluate(YnE,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiHx s t ev rec D B(fun k _=>Y67 s t r k C Run)_).
intros a A;apply(YLr s t ev r C Ev Run).
intros i I;apply(YiI0 ev rec a i Fr A);cbn in I;lia.
Qed.

Lemma YiI2 {F}(s t:state 64 F)ev rec hp empty:
mapped s ->YH ev ->YF s ev ->
Yo s hp ->w2n hp<=scratchStart ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s ev 216=panSem.Word(n2w 0) ->
evaluate(YoF,s)=(None,t) ->YiHy s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(YiI0 ev rec a j Fr A);cbn in J;lia. }
destruct(Ydgo s t M Run)as(len&N&Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)N Ev Emp Run)as(Gl&Keep).
apply YiHz;apply(YiHx s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(YSg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydg5 s t ev hp len(n2w 0)(proj1 M)Ev Ptr Hi Lo
ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit Run)
as(Keys&Span&_&_&_&Keep).
change(w2n Yz)with scratchStart in Span.
assert(Stop:Yo t(Y9w hp len))by(unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+intros l(h&Ph&Lim);unfold Yo in Ptr;rewrite Ptr in Ph;injection Ph as<-.
exists(Y9w hp len);split;[exact Stop|change(w2n Yz)with scratchStart;lia].
+intros a A H;refine(Keep a _(Away a A)).
destruct H as[(h&Ph&Lim)|High];[left|right;lia].
unfold Yo in Ptr;rewrite Ptr in Ph;injection Ph as<-;lia.
+intros bs tx msg fence first owns Rt.
refine(YFz s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
*unfold Y9w,Yab;apply aligned_align.
*change(w2n Yz)with scratchStart;lia.
*now rewrite Keys,FLOOKUP_UPDATE.
*now rewrite Keys,FLOOKUP_UPDATE.
*intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.

Lemma YiI3 {F}(x s t:state 64 F)parent prev rest hp:
YH parent ->Yct s parent prev ->Yo s hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->
forall a,YB b len a ->YaJ(w2n a+8)(globals s)) ->
YiHy s t parent prev ->YR8 x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older(D&Grow&Keep&_).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(YyB s parent prev hp a(YeK s parent prev Full)Fr Ptr A)as[H|H].
+apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yz)with scratchStart;lia].
+refine(Keep a(or_intror H)(or_intror _)).
pose proof Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct H as[(_&_&S)|[->| ->]];[exact S| |];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h&_&L&B);change(w2n h<=scratchStart)in B;lia.
Qed.
End QcQ7.

Module QcQ8.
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
Import QmG QGK Qeo Qb6 Qbyw Qbz9 QY Qap QfN Qa1 QQ QdL QsJ QwG QaE Q48 Q5f Qcg QJ QcQ7 QcQ3 Qy3 Qkm Qiu Qkr QmS QN Qaq Qat Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Lemma YiI4(s t:S)args ev rec r:
mapped s ->YH ev ->Ya3 s ev rec ->
Yiq s ev ->YFC s ev rec ->Yct s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
globals t=globals s/\
(forall a,Yec s ev a ->memory t a=memory s a) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit(l&Slot&Place)Full Run Flow.
destruct(YhM3 s t args ev rec r M Fr St Fit Run Flow)as(-> &G&_).
split;[exact G|].
destruct St as(Ev&Cur&Empty&base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest).
unfold Yiq,Ybi in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YaN YI(discard "stack_push" args)s)as(k&W).
destruct(YCu _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&j&A&L&Body&_& -> &_).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)
by(exists vs;exact(conj A(conj L(Yet9 _ _ _ _ _ Run)))).
destruct(YCU s args body ls sh(proj1 M)Enter)as(-> &Width).
pose proof(YYb(set_locals ls(dec_clock s))z ev base cap sp rv M Fr Ev B Sp Cap
(proj1 Fit)(proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Body)as Keep.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(YeK s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+assert(Apart:(forall q,Yj s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YRj s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold Ylw;lia.
+destruct(YfAk s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
apply(YiI0 ev rec a 16 Fr(or_introl Below));lia.
- intros a A0;apply Keep;[unfold Ylw;lia|apply(YiI0 ev rec a 16 Fr(or_introl A0));lia].
Qed.

Lemma YiI5(x s u t:S)args ev rec rest r:
mapped u ->YH ev ->Ya3 u ev rec ->
Yiq u ev ->YFC u ev rec ->Yct s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart) ->
YR8 x s u ev rest ->
evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\
YR8 x s t ev rest/\forall bs tx msg fence first,Yb6 u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old(D&Grow&W&Park)Run Flow.
pose proof(Ynl s u ev rec P D Grow W)as Pu.
destruct(YiI4 u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G&Words&Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+now rewrite G.
+intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(Y5G u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b(Y5G s u ev rec b P W B)).
+intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold YB in A;lia.
- intros bs tx msg fence first owns Rt.
refine(YiS u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcQ8.

Module QcQ9.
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

Import Parameters.
Import SourceSemantics.
Import Qb6 Qbz9 QbzA QY QyU QBj QvX Qap QfN QrI Qa1 Qrw QQ QWN Qxx Qrj QwB Qcg QcQ7 QcQ8 QcQ3 QaS Qy3 Qkm QN Qaq Qba Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Definition YiI6(x s:S) (rest:list(word 64*word 64)):=
forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->
forall a,YB b len a ->YaJ(w2n a+8)(globals s).

Theorem YiI7(x s t:S)p ev rec rest r hp:
(p=YzQ \/p=Yt3) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
Yo s hp ->w2n hp<=scratchStart ->Yj s ev 216=panSem.Word(n2w 0) ->
Yiq s ev ->YFC s ev rec ->Yct s ev rec ->
YiI6 x s rest ->
(forall p0 q,List.In(p0,q)rest ->forall b len,Yev x p0 b len ->w2n b+len<=scratchStart) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YR8 x s t ev rest/\forall bs tx msg fence first,Yb6 s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq YoF(Yza p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Ypr YoF(Yza p)s t r
ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto)
(proj1 M)Run Flow)as(u&Data&Push).
pose proof St as(Ev&Cur& (empty&Emp) &Pl).
pose proof(YiI2 s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(YiI3 x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(YfTf s u ev rec hp empty M Ev Fr(or_introl Zero)Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys YoF s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
pose proof(YfTt s u ev rec St W K)as Su.
assert(Fu:Yiq u ev).
{ unfold Yiq,Ybi,Yj in*;rewrite !W by(unfold hcell,YdJa;tauto);exact Fit. }
assert(Lu:YFC u ev rec).
{ refine(YhMS s u ev rec _ Log);intros i[->|[->| ->]];unfold Yj.
- apply W;unfold hcell,YdJa;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,YdJa;tauto. }
assert(Args:exists args,Yza p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists[YXD 0]|exists[YXD 1]];reflexivity. }
destruct Args as(args&Eq);rewrite Eq in Push.
destruct(YiI5 x s u t args ev rec rest r(YQ _ _ _ _ Data M)
Fr Su Fu Lu Full Bound Span Push Flow)as(Heap&End&Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yz)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(YeL s u t);[exact(proj2(proj2(proj2 Alloc))_ _ _ _ _)|apply Pass]].

Qed.
End QcQ9.

Module QcQA.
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
Import QkP Qbz9 QbzA QY QyU QBj Qap QfN QQ Qrj QwB Q48 Qcg QcQ7 QcQ9 QcQ3 Qy3 Qkm QN Qaq Qba Q87 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

 
Lemma YiI8(x s u v:S)ev rec rest:
Yct s ev rec ->YR8 x s u ev rest ->YR8 x u v ev rest ->
YR8 x s v ev rest.
Proof.
intros P(D&Grow&Keep&Park) (Dz&Gz&Kz&Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite<- (Keep q Q);apply Kz.
refine(Y5G u s ev rec q(Ynl s u ev rec P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y5G s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition YZH(s:S)ev rec:=
Ya3 s ev rec/\Yiq s ev/\YFC s ev rec/\
Yj s ev 216=panSem.Word(n2w 0).

Lemma YiI9(s t:S)ev rec:
YZH s ev rec ->YTd s t ->parent_fields s t ev ->
Yj t ev 88=Yj s ev 88 ->YZH t ev rec.
Proof.
intros(St&Fit&Log&Zero)Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold Yz3;cbn;lia]. }
refine(conj(YfTt s t ev rec St(YfTW _ _ _ F)Keys)(conj _(conj _ _))).
- unfold Yiq,Ybi in*;rewrite !K by tauto;exact Fit.
- refine(YhMS s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.

Theorem YiIA(s t:S)child ev rec rest r hp bs tx msg fence first:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yo s hp ->w2n hp<=scratchStart ->YZH s ev rec ->Yct s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,Yev s p b len ->w2n b+len<=w2n hp) ->
w2n msg+176<=w2n hp ->
(forall a,evaluate(YhR,s)=(None,a) ->
Yj a msg 32=Yj s msg 32/\
(forall p,scratchStart<=w2n p ->memory a p=memory s p) /\
YR8 s s a ev rest/\YeP s a bs tx msg fence first) ->
evaluate(Yjx,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t msg 32=Yj s msg 32/\YiHi s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target&High&Span&Pass).
assert(H:forall i,i<=232 ->Yj a ev i=Yj s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:YZH a ev rec).
{ refine(YiI9 s a ev rec Ready(pre_keys _ _ _ _(proj1 M) (or_introl eq_refl)Roll)_(H 88 ltac:(lia))).
intros i I;apply H;unfold Yz3 in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:YZH c ev rec).
{ refine(YiI9 a c ev rec Ra(fun k _=>Y67 a c None k(proj1 Ma)Account)
(YfTa a c ev None(proj1 Ma)Ev Fr Account)_).
apply(YLr a c ev None(proj1 Ma)Ev Account).
intros j J;apply YfTT;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:Yo a hp)by(unfold Yo;rewrite(YfTm YhR s a None(proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:Yo c hp)by(unfold Yo;rewrite(Y67 a c None _(proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,Yo u hp ->YiI6 s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold YB in Cell;change(w2n Yz)with scratchStart;lia. }
pose proof Span as(D&G&W&_).
pose proof(Ynl s a ev rec Full D G W)as Fa.
pose proof(YiI1 a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YiI3 s a c ev rec rest hp Fr Fa Pa Hi(Old a Pa)(YiHz a c ev rec Tail))as Ac.
pose proof(YiI8 s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc&Gc&Wc&_).
pose proof(Ynl s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St&Fit&Log&Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,Yev s p d len ->w2n d+len<=scratchStart)
by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(YiI7 s c t YzQ ev rec rest r hp(or_introl eq_refl)
(YQ _ _ _ _ Account Ma)Fr Low Gap St Pc Hi Zero Fit Log Fc(Old c Pc)Bound End Flow)as(Heap&Ct&Last).
split.
{ rewrite<-Target;unfold Yj.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(YiI8 s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more&Ra0&Sub).
exists more;exact(conj(Last bs tx msg fence first more(proj2(proj2(proj2 Tail))bs tx msg fence first more Ra0))Sub).
Qed.
End QcQA.

Module QcQB.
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
Import Qb6 QPb QBM QayX Qk8 Qb8 QFZ QT QU Qun Qap QfN QQ Qrj QbDE QaE QwB QcQA QcQ3 Qkm QmS QaR QN Qaq Qat Qad QAs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Import ListNotations.

 
Lemma YiIB {F}(s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop):
mapped s ->Ya s(strlit "child")child ->YH child ->
YpF s child ->Ybg s child msg ->
Y7 s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(YhR,s)=(None,t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A&B)|(bound&account&storage&Access&_)].
- destruct(YaN YI YhR s)as(k&Debit).
destruct(YeYj s t child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
exact(conj(YiS s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a))
(conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp&old&fresh&warm&_&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_).
destruct(YTG s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_&AR&SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVp s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaN YI(Yh guestFn_rollback_child_access)en)as(k&Debit).

destruct(YfSY en last bs tx msg fence first owns child bound account storage ret k M Name Fr
(Yit s en bound child account storage eq_refl Access)Links
(YiS s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
Bs Tx Msg Body Debit)as(_&Post&Keep&Write&_).
split.
+refine(YiS last(set_locals(locals s)last)_ _ _ _ _ _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+split;[exact Keep|].
intros a High;apply Write;intros[A|A];change(w2n hp<=scratchStart)in Hi.
*pose proof(YeYm _ _ _ AR a A);lia.
*pose proof(YeYm _ _ _ SR a A);lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiIC(s:S)ev rec(rest:list(word 64*word 64))bs tx msg fence first:=
exists owns,Y7 s bs tx msg fence first owns/\
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\
forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,Yev s p b len ->owns b len.

Theorem YiID(s t:S)child ev rec rest r hp bs tx msg fence first:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yo s hp ->w2n hp<=scratchStart ->YZH s ev rec ->Yct s ev rec ->
Ya s(strlit "child")child ->YH child ->
YpF s child ->Ybg s child msg ->
YiIC s ev rec rest bs tx msg fence first ->
evaluate(Yjx,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t msg 32=Yj s msg 32/\YiHi s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links(owns&Rt&Bs&Tx&Msg&Older)Run Flow.
pose proof Rt as(h0&_&_&_&H0&_&_&_&_&FM&MF&FH&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
refine(YiIA s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia)_ Run Flow).
- intros p q I b len L.
pose proof Rt as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(proj2(proj2(Bounds b len(Older p q(or_intror I)b len L)))).
- intros a Call.
destruct(YiIB s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)
as(_&Keep&High).
split.
{ unfold Yj;apply(Keep fence(w2n first-w2n fence)_ Msg).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
*intros l(h&H&B);exists h;rewrite(YfTm YhR s a None(proj1 M)(or_introl eq_refl)Call);auto.
*intros w W;pose proof(YeK s ev rec Full)as Pair.
destruct(YyB s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(YJo s ev rec hp w Pair Fr Ptr W Old)as(b&len&Seg&Cell).
exact(Keep b len w(Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
*intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+intros X RX;pose proof(Yid s bs tx msg fence first owns X Rt RX)as Both.
destruct(YiIB s a child bs tx msg fence first _ M Ch Fc Rdy Links Both
(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post&_).
exact(ex_intro _ _(conj Post(fun b len(I:X b len)=>or_intror I))).
Qed.
End QcQB.

Module QcQC.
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
Import Qb6 QHg Qqp Qbfp QY QZ Qap QfN QbY QOb Qac QlZ QcPz QcQ4 QcQB QcPy QHC QeN Qkm QaR QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition Y5N {F}(s:state 64 F)parent prev rest bs tx msg fence first:=
Ycp s bs tx msg fence first((parent,prev)::rest) /\
YjH s bs tx msg fence first parent.

Definition YiIE {F}(s:state 64 F)bs tx msg fence first:=
exists owns,Y7 s bs tx msg fence first owns/\
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence).

Lemma YiIF(s u:T)child rec parent prev rest bs tx msg fence first:
YaK s child rec((parent,prev)::rest) ->
Yr5 s msg ->YrT s bs tx msg fence first ->
(forall p q,List.In(p,q)((parent,prev)::rest) ->YH p) ->
Yyw s((parent,prev)::rest) ->
Yj4 s u ->pop_transfer s u parent prev rest bs tx msg fence first ->
Y5N u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack(High&_) (Full& (D&Grow&W&_) &Pass&_).
pose proof(Ynl s u parent prev Full D Grow W)as Next.
destruct(YiHb s u child rec parent prev rest bs tx msg fence first C Floor Own
(Frames parent prev(or_introl eq_refl))Next(YiHV s u parent prev Full W)Pass)as(_&Logs).
split;[|exact Logs].
destruct Own as(owns&Rt&Seg);destruct(Pass owns Rt)as(more&Ru&Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&n&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yz)with scratchStart in High.
assert(Back:Yev s p b len).
{ refine(YBJ s u p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q(or_intror I)b len(or_introl Back)))
(Floor child rec _ C p q(or_intror I)b len(or_introl Back))).
Qed.

Lemma YiIG(en x:T)parent prev rest bs tx msg fence first:
Yl x=Yl(Yfj en parent prev) ->
Y5N en parent prev rest bs tx msg fence first ->
Y5N x parent prev rest bs tx msg fence first/\
(YiIE en bs tx msg fence first ->YiIC x parent prev rest bs tx msg fence first).
Proof.
intros Eq((owns&R&Seg) &Log).
assert(Pass:Yb6 en x bs tx msg fence first).
{ apply(YeL en(Yfj en parent prev)x).
- exact(proj1(YglN en parent prev bs tx msg fence first)).
- exact(Ya1 _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:Ycp x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold Yev,Yj;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold YjH,Yj;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above&Q&Rq&A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X&Rx&Bs&Tx&Msg).
destruct Chain as(Q&Rq&A).
exists(fun b n=>X b n \/Q b n).
refine(conj(Yid x bs tx msg fence first X Q(Pass X Rx)Rq)
(conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End QcQC.

Module QcQD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters SourceSemantics.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e QAI QbM QlN QaAE Qgr QS6 QgD QcN QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP.

Import QM8 QiM Qoh QeI Q1c QaI Qfv QgL QajE Qbz.

Import Qee QlF QQS Qg6 Qcc QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.

Import QGJ Qgd Qct.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma Y5F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
YaZ t bs pl rows n bo arr tx log builder ->
forall hp stop,Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros Group(_&_&_&_&_&_&_&_&G1&G2&_)hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite G1 in B;injection B as<-;rewrite G2 in U;injection U as<-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(YhD s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybl s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YeoG s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YeoG s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem YiIH input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ycx bs pl rows n bo arr tx log buf extra last/\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\
(Yaw en ->Yaw last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart)
(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjQ en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeF3 input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(YuU en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)
Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeF6 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd7b input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).

split.
- exact(YZA en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
apply(Y5F en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte).
intros h0 x Ph;unfold Yo in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Import Qah QT Qjb Qh8 Qa9.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YiII input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yaw t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(YeoN bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehC Here));exact Nib. }
destruct(YiIH input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QcQD.

Module QcQE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Import QGJ Qs7 Qqd Qfd Qbp QDG Qau QT QgB QaB QbV QbL.
Local Abbreviation account:= (Yh guestFn_get_account).

Import QcQD Qgd Qct.
Theorem YiIJ input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yaw t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycx bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YvS in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiII input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Yce s en eq_refl Links)Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Yce z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\
Yaw mid).
{ destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(YZA b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].

refine(Y5F b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top
(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
exact(conj Lt(conj Ct(Yce mid t Result W))).
Qed.
End QcQE.

Module QcQF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match Y9l with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example YeAS:Y9l=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yen7:
prefix_target(Yfe "acct")[strlit "sender"]check=Some Y9l/\
arithmetic_prefix(Yfe "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qb2P Qb2R QcEZ.

Import Qbi QcQE Qgd Qct Qag QlF Qee Qg6 Qcp.
Lemma YG3 {F}(s t:state 64 F):
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yaw s ->Yaw t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(YhD s t tx Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;exact(YA6 s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(YhG s t hp r Mem Dom Byte R)W)].
Qed.
Theorem YiIK input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8h s tx h ->
query_owned regions key ->Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
Yaw s ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya next(strlit "sender")key/\YCS next tx key/\
Ycx bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yen7 as(Prefix&Pure).
destruct(YgF _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjO _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6A _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemg input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite YeAS in Sub,Seen.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbh.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbh.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Y8h en tx h).
{ apply(Yen3 s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhm1 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Yce seen en eq_refl).
exact(YG3 s seen Data(YbD _ _ _ _ Seen)
(Qbh.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiIJ input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(Yce mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcQF.

Module QcQG.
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
Import QaA Qb2 QIF Qbig QbiP Qqp QbfZ QT QU Qjd QrX Qcb QQ Qab QJ Qac QvV QbMH QqP QaI QN Qaq QHJ Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YiIL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:
let Tables:=fun u:state 64 F=>Yam u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
Yb4 s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(Yh guestFn_set_code)s YiD en/\
mapped en/\Tables en/\Yaw en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycy hp 32 a ->YB hp 32 a) /\
YgrG s en bs tx msg fence first hp/\Yfu s en tx msg/\YqM s en bs tx msg/\
Yj4 s en/\YEo s en bs tx msg fence first/\
evaluate(YiD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygri s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylo _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfwJ s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YMA s en bs tx msg fence first hp next
(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)
R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _)
(or_intror(Yka bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U)Links)as Le.
destruct(YgrH s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(YgkV s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(Yns hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc0 s hp p H Ptr)in Bound;lia].
Qed.
End QcQG.

Module QcQH.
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
Import QaA Qgd Qb2 QIF QbiP QbiQ Qb6 Qqp QbfY Qbii QbfZ QY QT QU QrX Qcb QQ Qab QJ QaV Qac QCo QcQG QiD Qaa QaI QN Qaq QHJ Qbp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition Y1D(s t:state 64 F):Prop:=
Yaw t/\YgkR s t/\Yb6 s t bs tx msg fence first/\
YEo s t bs tx msg fence first/\Yfu s t tx msg.

Definition YiIM(s t:state 64 F)hash:Prop:=
Y1D s t/\YgrG s t bs tx msg fence first hash.

Lemma YiIN(s x y:state 64 F)hash:
YiIM s x hash ->Y1D x y ->YiIM s y hash.
Proof.
intros((_&H&P&W&C) &Hash)(L&H' &P' &W' &C').
split;[|intros owns T;exact(P' _(Hash owns T))].
exact(conj L(conj(YgkS s x y H H')
(conj(YeL s x y _ _ _ _ _ P P')
(conj(YgkU s x y bs tx msg fence first P W W')
(YgB s x y _ _ C C'))))).
Qed.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YiIO pl rows n bo arr log builder(s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
Yb4 s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->
mapped x ->YiIM s x hash ->(forall a,Ycy hash 32 a ->YB hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Y1D x y) ->
(forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->YiIM s x hash ->Ya x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Y1D x y) ->
Y1D s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YiIL s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret
M R Links Code Len Addr Scratch Low Run)
as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiIM s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YK8 s en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yd0 en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiD en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaO _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiIM s x hp).
assert(Current:forall x,I x ->Yam x bs pl rows n bo arr tx log builder msg fence first).
{ intros x((_&_&P&_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L&_) &_).
apply(YiIN s x y hp Px).
refine(conj(Yce x y E L)(conj(YK8 x y(Ymx x y E))
(conj(Ya1 x y _ _ _ _ _ E)(conj _
(Ygy x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygrk en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(YiIN s x y hp Px).
destruct(YgrI x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(Yty x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)
p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YK8.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Yc0 x p q H Q)in Bound;lia].
+apply(YgkV x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIN s x y hp Px(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(YiIN s x y hp Px(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty)). }
exact(proj1(Move fin t(YQ _ _ _ _ Run M)Back Pfin)).
Qed.
End Publish.
End QcQH.

Module QcQI.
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
Import QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QY QT QFr QEP QU QQ Qab QJ Qac Qag QcQH QbLk QaI QmS QN Qct.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y1D F bs tx msg fence first.

Lemma YiIP(x y:state 64 F):
Yaw x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(YG3 x y E D B L)(conj _(conj _(conj _(conj _(Y5x x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(YiS x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl)ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold Yj;now rewrite Mem.
Qed.

Lemma YiIQ(s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_&H&P&W&C)(L&Hy&Py&Wy&Cy).
exact(conj L(conj(YgkS s x y H Hy)
(conj(YeL s x y bs tx msg fence first P Py)
(conj(YgkU s x y bs tx msg fence first P W Wy)(YgB s x y tx msg C Cy))))).
Qed.

Theorem YiIR(s t:state 64 F)key ret pl rows n bo arr log builder:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->Ya s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->
Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(YiIQ s x y Sx(YiIP x y(proj1 Sx)E D B)). }
assert(Pt:P t).
{ refine(YZV s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(Yl y)).
{ intros Sy;exact(Lift y(YiIQ s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(_&_&Pass&_);destruct(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyE s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yx1 s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(YiIP s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End QcQI.

Module QcQJ.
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
Import QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.

Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@Y1D F bs tx msg fence first.
Definition clear_effect(s t:state 64 F):Prop:=
Step s t/\Yj t tx 32=Yj s tx 32.

Lemma YiIS(s x y:state 64 F):
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
clear_effect s x ->clear_effect s y.
Proof.
intros D M B(X&Cell).
split;[exact(YiIQ bs tx msg fence first s x y X
(YiIP bs tx msg fence first x y(proj1 X)D M B))|].
rewrite<-Cell;unfold Yj;now rewrite(f_equal fst D:memory y=memory x).
Qed.

Theorem YiIT(s t:state 64 F)ret:
mapped s ->Yaw s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
(forall b u v value,
(b=Yh guestFn_htab_set \/b=Yh guestFn_sk_make \/b=Yh guestFn_jdel) ->
reached clear_storage s b u ->mapped u ->clear_effect s u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->
clear_effect s t.
Proof.
intros M L Run Writer.
refine(Yhpr s t(clear_effect s)ret M Run _ _ _ _).
- intros x y E;exact(YiIS s x y(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros x y _;exact(YiIS s x y).
- intros b u v value Kind At Eval Prev.
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At(path_mapped _ _ _ _ M At)Prev Eval Time)as(Post&Cell).
exact(conj(YiIQ bs tx msg fence first s u v(proj1 Prev)Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(YiIP bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QcQJ.

Module QcQK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgd QIF QbaV Qb6 QbfY Qb8F QY QT Q1X Qa3 QU QdC QZ QaC QQ Qab QJ Qac Qb9 Qb8U QvV QcQJ QcQI QiD Qb2w Qkk QiH Qazx QlP QaI QaR QN Qaq Qas QaQ Qad Qbt QaW Qcp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiIU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->Ybt s log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(J&Cap)Before After Slot T K Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yecs(Yh guestFn_jdel)s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)
as[Early|(en&fin&rv&At&Ev&Ft&Pen&Te&_&Fields&_&hp&next&H&Hen&Aln&Span&BG&TG&_&_&De&Be&Jf)].
{ exact(conj(YiIP bs tx msg fence first s t Links Early Dom Byte)
(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0&_&_&_&_&_&Lim&_&TF&FM&Top&Fit&Bs&Ts&_).
assert(Se:Yj en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:Yaw en).
{ refine(YMA s en bs tx msg fence first hp next base log YJ 0 R H Hen
(proj1 Span)(or_intror(conj Before After))(or_introl Own)BG TG De Be(N.le_0_l _)(or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h&outer&Ptr&Val&Rs).
change(Yj en tx 32=Word(Yx outer))in Val.
assert(A:tab=Yx outer)by congruence;subst tab.
unfold Yo in Ptr;rewrite Hen in Ptr;injection Ptr as<-.
assert(Target:exists h q,Yo en h/\Yx q=Yx outer/\YaP en h q)
by(exists next,outer;auto).
assert(Pres:Yb6 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Yqu s bs tx msg fence first extra base Rt R)as Both.
apply(Yd0 en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YU4 s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(Yf2r en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(YvG en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,Y7 s bs tx msg fence first X ->
forall b len a,X b len ->w2n tx<=w2n b ->YB b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybl en tx _ _ spec Tx Member)as(pre&item&post&Fresh& ((_&Sl) &_)).
change(Yj en tx 32=Word(Yx item))in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=outer)by(apply(Ya7 en h2 next item outer Rd(proj1 Rs));congruence).
subst item;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Clear b len c k O Hit);unfold YB,YU in*;lia.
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
- apply(Yce fin t Ft).
exact(Yf3Q en fin bs tx msg fence first base spec _ rv Pen
ltac:(left;left;left;auto)ltac:(left;right;auto)L Member Se Me Te Ev).
- split;[|split;[|split]].
+apply YK8;split.
*intros a Hi;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c&len&Seg&C0);pose proof(YiI en next outer c len Rs Seg);unfold YB in C0;lia.
*split.
-- intros k I;

exact(YbG k _(Ybx k 10)(Yh guestFn_jdel)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run).

-- split;[exact Dom|].
intros low(h&Ph&Rg);unfold Yo in H;rewrite H in Ph;injection Ph as<-.
exists next;split;[exact P|lia].
+exact(YeL s fin t bs tx msg fence first(YeL s en fin bs tx msg fence first Pres Del)
(Ya1 fin t bs tx msg fence first Ft)).
+intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia)C).
+refine(YgB s en t tx msg
(YgXF s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(YgB en fin t tx msg _(Ygy fin t tx msg Ft)).
exact(YgXE en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)
Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
Qed.
End QcQK.

Module QcQL.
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
Import QaA QbZ3 Qb6 QbfY QY QT QdI QZ Qd5 QQ Qa8 QvV QcQJ QaI QN Qaq Qaz Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiIV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->Yaj bs tx ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(Lo&Hi)Key Run.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(Yjp s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(T:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YB in C;try lia.
assert(O:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YU in Away;lia. }
split.
2:{ unfold Yj;apply W;rewrite Yq by lia;lia. }
split.
- refine(YMA s t bs tx msg fence first hp hp _(YE bs)64 0 R H T(N.le_refl _)
(or_intror(conj Lo Hi))ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)
ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+apply YK8;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+exact(YZl s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
+intros owns Rt b len O Lb a C;apply W;unfold YB in C;lia.
+exact(YgV7 s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QcQL.

Module QcQM.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb8a QbfY QY QT Q1X QU QZ QQ Qb9 Qb8c QcQJ QiD QzR QaI QaxV QaR QN Qaq Qas Qbiq Qnw Qaz QaQ Qad QaW Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiIW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:
let key:=YE bs in
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->w2n key+59<=w2n tx ->
Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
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
destruct(YDw _ _ _ 2%nat spec Tx eq_refl)as(q&AtQ& (_&Eq) &Width&_).
change(Yj s tx 24=Word(Yx q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(Ya7 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(Yau r=52)in Width.
assert(Q:Y7X s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(Ygrv s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:Yaw t).
{ exact(Yf3r s t bs tx msg fence first base false spec tab key(n2w 1)ret R
ltac:(left;left;left;auto)ltac:(left;right;auto)Links ltac:(discriminate 1)Member Slot M T K V(or_introl Q)Run). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->
Y7 t bs tx msg fence first extra/\
(forall b len a,extra b len ->YB b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(Yf3m s t bs tx msg fence first spec tab key(n2w 1)ret both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
M(Yqu s bs tx msg fence first extra base Rt R)Member Q Slot T K V Run)as(Fin&Keep&_).
split;[exact(Yd0 t bs tx msg fence first both extra(fun b len I=>or_introl I)Fin)|].
intros b len a O;exact(Keep b len a(or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold Yj;apply(proj2(Post base R)tx 72);[left;right;auto|unfold YB;rewrite Yq by lia;lia]. }
refine(conj L(conj _(conj(fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(YoS s t hp ret M H Al Lim Run)as(Keys&top&P&_&Grow).
apply YK8;split.
+rewrite<-A in T;exact(YK2 s t hp r key(n2w 1)ret(proj1 Tr)H Lim M T K V Run).
+split;[intros k I;apply Keys;cbn[YwR map List.In];cbn[List.In]in I;tauto|].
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
End QcQM.

Module Qwx.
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
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.

Definition YiIX {F}(start:state 64 F):Prop:=
forall en t bs pl rows n bo arr tx log builder msg fence first ret,
reached QG.entry_call start clear_storage en ->mapped en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yaw en ->Ybt en log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
Y1D bs tx msg fence first en t.

Theorem YiIY input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YiIX(set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links(J&Cap)Before After Run.
pose proof R as(h&_&_&_&_&_&Lim&BL&TL&MF&Ff&Fh&Bs&Ts&_).
set(key:=YE bs).
destruct(Ygry input ctxt s0 k en clear_storage en bs tx log D Root(reached_root _ _)Bs Ts J BL)as(Buf&Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).
refine(proj1(YiIT bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu((Lu&_&Pu&_) &Cell)Eval _.
pose proof(Pu(YS bs pl rows n bo arr tx log builder fence first)R)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tu&_).
pose proof(proj1 M)as Code.
pose proof(Ym3 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(Y0H en u tx Code At Tu)as(tab&arg&_&Field&T&K&V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia)At)as Key.
exact(YiIW u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia)Field T Key V Eval).
- refine(YiIV u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu(conj Low(N.le_trans _ _(w2n tx)Gap ltac:(lia)))_ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(YW7 en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
refine(YiIU u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After(eq_trans Cell Slot)Tab Arg Eval).
split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End Qwx.

Module QRv.
Import Base Classical.
Import words.
Import panSem.
Import QaI Qbt Qb9 Qr2 QM8 QgL QeI Qct QlF Qee QaW QaQ Qad Qaz QY QaH Qbb Qcp Qas.
Open Scope N_scope.
Import ListNotations.

 
Lemma YvE {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->w2n(YE bs)+59<=w2n tx ->
YdR s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&B&T&_&Bind&_&Group&_).
destruct(Links bs tx B T)as(Order&Fields&Block).
assert(Row:forall spec,List.In spec tx_rows ->
exists item,Yan s tx(record_offset spec)(Yx item) /\
YaP s hp item/\Yau item=record_key_size spec).
{ intros spec I.
destruct(Ybl s tx tx_rows fresh spec Bind I)as(pre&actual&post&Ord&Slot&Width&_).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top&r&H&V&Tr).
assert(E:actual=r)by(apply(Ya7 s hp top actual r Ready(proj1 Tr));
pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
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
End QRv.

Module QcQN.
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
Import QbJ QbhK Qhh QbXO QCe QbbZ QbfY QT QU Qan QSs Qaj QgL QQ Qc5 Qab Qai QOh QJ QaV QRv Qfd Qnx Qaa QaI QN Qqd QG Qaz Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YiIZ input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=Yh guestFn_get_account in
reached QG.entry_call start opt en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yaw en ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yaw t/\YgkR en t/\YrJ en t bs tx msg fence first/\YgR8 en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(YvE en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
destruct(YgpI input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))Key New Floor Run Time)
as(((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt) &Pass&Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto. }
split;[|exact(conj Pass Rec)].
destruct(Yk3 en bs tx msg fence first target New(proj2(proj2 Ix)))as(TK&_).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd9N input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite YvS in Site,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(YnC en e tx 8 20 target eq_refl TK)as Tk.
pose proof(Yn _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(YaO _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(Yim en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(YgaJ input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite P0;exact(YKC en t p rv Me P0 Whole).
*apply(YsV en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(Yfa2 en t low rv(proj1 Me)A Whole).
Qed.
End QcQN.

Module QcQO.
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
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY QT QU Qan Qaj Qu4 Qm5 QgL QQ QbT Qab Qai QJ Qag QcOc QRv QcQN Qaa QaI QN QdF QG Qaz Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiIa input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=Yh guestFn_get_account in
reached QG.entry_call start opt en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yaw en ->Ya en(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yaw t/\YgkR en t/\YrJ en t bs tx msg fence first/\Yfu en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(YvE en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
assert(Q:YiDh en bs tx target).
{ destruct New as[S|N];[now left|right;exact(Yk3 en bs tx msg fence first target N(proj2(proj2 Ix)))]. }
pose proof(proj2(YiDi input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(YiIZ input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key Made Run Time)as(L&H&Pass&_).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
assert(Mode:Yd5 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(YfZ en bs tx target(proj2(proj2 Ix))Mode)as(Tx&Bl).
split.
2:{ exact(conj(YgkT input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target
D Root(path_mapped _ _ _ _ Map Root)R Tx Key U P Run Time)
(conj(YhF8 input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P Ix Key(or_introl Sep)Floor Run Time)Records)). }
assert(Post:Ybu t bs pl rows n bo arr tx log builder msg fence first).
{ refine(YLL input ctxt s0 k opt en en t rv
(fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first)D Root
(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))_ _ _ _ Run).
- intros u w Frame L.
exact(Yel u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&L)Heap.
exact(Yr0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(YfvC input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target
D(Yn _ _ _ _ _ _ Root At)U P ltac:(lia)L Floor(Ad target Key)Sep Body). }
destruct Post as((h&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_) & (_&BI) &Ft&Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as<-;injection G as<-;auto.
Qed.
End QcQO.

Module Qwu.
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
Import Qhh QT QU Qan Qm5 Qai QJ QcQO QcQH QaI QN QG Qaz Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiIb {F}(start:state 64 F)lower:=
forall en t target rv bs pl rows n bo arr tx log builder msg fence first,
reached QG.entry_call start(Yh guestFn_get_account)en ->
w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yaw en ->Ya en(strlit "addr")target ->
(YcL bs target \/Ycb en bs tx msg fence first target) ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Y1D bs tx msg fence first en t.

Lemma YiIc input ctxt s0 k lower bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=bound ->YiIb start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QcQO.YiIa input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key New Run(N.le_trans _ _ _ Le Time))as(L&H&Pass&C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End Qwu.

Module QcQP.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgd Qb2 QIF QbiP QbiX QbEd QbaV Qb6 QbfZ QbaW QVS QY QT Q1X QU QdC QZ QaC QQ Qab QJ QvV Qb8c QcJg QcGI QiD Qb2w QiX QaI QaR QN Qaq Qas QaQ Qad QaW Qct Qbir Qhh Qb8a Qm5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition journal_row(codeWrite:bool):=if codeWrite then Y4N else Build_record_table 16 20 24 32.
Definition YiId {F}(s:state 64 F)bs tx msg fence first key(codeWrite:bool):Prop:=
if codeWrite then
(exists owns,Y7 s bs tx msg fence first owns/\owns key 32) /\
(forall a,Ycy key 32 a ->YB key 32 a)
else YcL bs key \/Ycb s bs tx msg fence first key.

Lemma YiIe {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->YiId s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybt s log ->
Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Yaw t/\Yb6 s t bs tx msg fence first/\Yfu s t tx msg/\
YEo s t bs tx msg fence first/\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After(J&Cap)Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDf(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yo en next)by(unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,Y7 s bs tx msg fence first X ->X log YJ ->
Y7 en bs tx msg fence first X).
{ intros X Xs O;refine(YU4 s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0&os&fs&ws&Ptr&_&_&Bl&Tx&Fm&Mf&Fh&Bs&Ts&_&_&_&_&_&Bounds).
assert(L:Yaw en).
{ refine(YMA s en bs tx msg fence first hp next base log YJ 0 R H Hen
(proj1 Span) (or_intror(conj Before After)) (or_introl Own)BG TG De Be(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In(journal_row codeWrite)tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:Yj en tx(record_offset(journal_row codeWrite))=Word tab).
{ pose proof R as(h1&_&_&_&H1&_&_&_&T1&F1&F2&F3&_).
unfold Yo in H1;rewrite H in H1;injection H1 as<-.
rewrite<-Slot;unfold Yj;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row Y4N];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite)Member)as(hr&r&Pr&Sr&Tr).
change(Yj en tx(record_offset(journal_row codeWrite))=Word(Yx r))in Sr.
assert(A:Yx r=tab)by congruence.
unfold Yo in Pr;rewrite Hen in Pr;injection Pr as<-.
assert(Entries:Yb6 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both(Yqu s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(Yd0 en bs tx msg fence first both extra(fun b len I=>or_introl I)P). }
assert(Undo:Y7X en tab key).
{ destruct codeWrite.
- destruct Input as((X&Rx&O) &Q).
exact(Yf3q en tab key(Yf2o en tab key
(YgrX en bs tx msg fence first X tab next r key(Entries X Rx)O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen(proj1(L bs tx Bs Ts))_ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(Yb9 s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(Yce fin t Ft).
refine(Yf3r en fin bs tx msg fence first base false(journal_row codeWrite)tab key value rv Pen
ltac:(left;left;left;auto)ltac:(left;right;auto)L ltac:(discriminate 1)Member Se Me Te Ke Ve(or_introl Undo)Ev). }
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(Yqu s bs tx msg fence first extra base Rt R))as P.
destruct(Yf3m en fin bs tx msg fence first(journal_row codeWrite)tab key value rv both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
Me P Member Undo Se Te Ke Ve Ev)as(Fin&_).
exact(Yd0 fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YVC fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+pose proof Pen as Re.
refine(YgB s en t tx msg
(YgXF s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(YgB en fin t tx msg _(Ygy fin t tx msg Ft)).
refine(YgXE en fin bs pl rows n bo arr tx log builder msg fence first
(journal_row codeWrite)tab rv Re(Post base R)
Member ltac:(intros spec[->| ->];destruct codeWrite;cbn;lia)Se Me Te _).
left;exists key,value;auto.
+split.
*intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value a
M R Before After J Cap Member Slot T K V(reached_root _ _)Run(ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj(or_introl Low)C))))))).
*exact(YfaF _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value
M R Before After J Cap Member Slot T K V(reached_root _ _)Run).
Qed.
End QcQP.

Module QcQQ.
Import QaQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb2 QbiP QbfY QY QT QU QdC QaC QQ Qab QJ QcQP QcQH QiD QiX QaI QN Qaq Qnw Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiIf {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->YiId s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybt s log ->
Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Y1D bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(YiIe s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret
M R Links Input Before After Names Slot T K V Run)as(Lt&Pass&Records&W&High).
refine(conj Lt(conj(YK8 s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal&Cap).
destruct R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDf(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit Journal Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YoS en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split;[exact High|].

split.
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[YwR map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h&Ph&Rg);unfold Yo in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[unfold Yo;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.

Lemma YiIg {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yam origin bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->YgrG origin s bs tx msg fence first key ->
(forall a,Ycy key 32 a ->YB key 32 a) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybt s log ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Y1D bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key/\len=32)).
pose proof(Hash base Orig)as Both.
refine(YiIf s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M
(Yd0 s bs tx msg fence first both base(fun b len I=>or_introl I)Both)Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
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
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QGK QkP Q3a Q7a Qqp Qbyz QY QZ Qap QfN QbP QiP QcQ4 QcQ3 QaS QeN Qkm QN QoN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YiIh {F}(en mid:state 64 F) (child:word 64):=
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\
(forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k).

Lemma YiIi {F}(en mid:state 64 F)child(rec:word 64):
YH child ->w2n rec<=w2n child ->
(forall a,w2n rec<=w2n a ->Y95 child a ->memory mid a=memory en a) ->
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->
YiIh en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply YKY;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.

Lemma YiIj(en mid:T)child parent prev rest bs tx msg fence first:
(forall p r,List.In(p,r)((parent,prev)::rest) ->
YH p/\w2n child+280<=w2n r/\Yct en p r) ->
YiIh en mid child ->
memaddrs mid=memaddrs en ->
(forall low,YaJ low(globals en) ->YaJ low(globals mid)) ->
YeP en mid bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YhM6 en mid p) ->
pop_transfer en mid parent prev rest bs tx msg fence first/\
forall p r,List.In(p,r)rest ->forall b len,Yev mid p b len ->Yev en p b len.
Proof.
intros Pack(High&_)D Grow Pass Park.
destruct(Pack parent prev(or_introl eq_refl))as(Fr&Low&Full).
assert(Span:YR8 en en mid parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Q;pose proof(YeK en parent prev Full)as Pair.
destruct(YfA8 en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YJo en parent prev hp q Pair Fr H Q Below)as(b&len&Part&Cell).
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
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
split;[exact(YBJ mid en p tab b len(eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|
exact(YBJ en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|
exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.

Lemma YiIk(x en:T)root stack child rec parent prev rest bs tx msg fence first:
nested_frames root stack((child,rec)::(parent,prev)::rest) ->
Yyw x((parent,prev)::rest) ->
Yj4 x en ->
pop_transfer x en parent prev rest bs tx msg fence first ->
forall p r,List.In(p,r)((parent,prev)::rest) ->
YH p/\w2n child+280<=w2n r/\Yct en p r.
Proof.
intros N Pack(High&_) (Full& (D&Grow&W&Park) &_)p r I.
destruct(Ylv _ _ _ _ _ N p r I)as(L&Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as<- <-;exact(Ynl x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab&k&n&o&cap&z&w&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(YfAQ x en root stack0 parent prev rest hp NP
(fun a b J=>Pack a b(or_intror J))H D Grow _
(fun a b c len J=>Park a b J c len)p r I).
intros a A;apply High;change(w2n Yz)with scratchStart.
destruct(YaM _ _ _ NP)as(((P&_) &_) &_);lia.
Qed.
End QcQR.

Module QcQS.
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
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QcQF QkP Qbfx QbiQ Q7a Qb6 QbiT Qbyz QY QT QU Qcx QZ Qap QbA4 QaF QQ QJ Qag QCo QcQR QeN Qkm QmS QN Qaq Qbp Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition publication_frame {F}(en mid:state 64 F)child message bs tx msg fence first(frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qcx.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
Yb6 en x bs tx msg fence first ->Yaw x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Yy mid=Yy y ->memaddrs mid=memaddrs y ->be mid=be y ->
Yj y msg 32=Yj x msg 32/\YiIh x y child/\YeP x y bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->forall b len,Yev en p b len ->
forall a,YB b len a ->memory y a=memory x a) /\
Yj y child 160=panSem.Word(n2w 0) /\Yaw y.

Lemma YiIl(en mid:T)child message bs tx msg fence first frames:
mapped en ->YF en child ->YH child ->
Ycp en bs tx msg fence first frames ->Yaw en ->
returned_deposit en en mid child message ->
publication_frame en mid child message bs tx msg fence first frames ->
Yj mid msg 32=Yj en msg 32/\YiIh en mid child/\YeP en mid bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->YhM6 en mid p) /\
Yj mid child 160=panSem.Word(n2w 0) /\Yaw mid.
Proof.
intros M A Fr(owns&R&Seg)Links Ret Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgrN en en mid child message hp M A H Cap Ret)
as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

assert(Pass:Yb6 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y5Y en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass
(Yty en x bs tx msg fence first owns _ _ R Step Links)Body MG D B)
as(Target& (Wy&Ky) &Reg&Park&Flag&L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold Yj in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&Room&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply YKY;auto].
+intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(YiS y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
+split.
*intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
*split;[unfold Yj;now rewrite Mem|exact(YG3 y mid MG D B L)].
Qed.
End QcQS.

Module QcQT.
Import Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab.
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
Import QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).

Lemma YiIm {F}(start en mid z:state 64 F)result child message bs pl rows n bo arr tx log builder msg fence first frames:
mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->
reached QG.entry_call start Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(result,z) ->
YiIb start(clock z) ->YiIX start ->w2n(YE bs)+59<=w2n tx ->
Ybt en log ->(exists floor,YbM bs tx log bo arr floor) ->
YH child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Ycp en bs tx msg fence first frames ->
(exists key,Yj en message 32=panSem.Word key/\
w2n child+280<=w2n(message+n2w 32)%w/\Ycb en bs tx msg fence first key) ->
publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names(floor&Before&Bo&Arr&Tx&_)Fr(sp&Sp&Bound)R(owns&Rt&Seg) (addr&Target&Above&Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(YaO _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass(YS bs pl rows n bo arr tx log builder fence first)R)as Rx.
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:YcL bs key \/Ycb x bs tx msg fence first key)
by(right;exact(Yb9 en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:Y1D bs tx msg fence first x y).
{ refine(YiIO bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv(clock z)
Mx Rx Links Code Len Addr(Yfst start x M Base(Yn _ _ _ _ _ _ Reach At))
Low Run Time _ _).
2:{ intros b u v w hash[->| ->]Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu&_&Pu&_) &_).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first
(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ At Hit))Low Gap
(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx)Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(Yb9 x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu&_&Pu&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
refine(YiIR bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiIf i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*destruct Readable as[S|N];[now left|right].
exact(Yb9 u i bs tx msg fence first key Pi(Yb9 x u bs tx msg fence first key Pu N)).
*exact(Ymb Qcx.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(Yn _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(Ymb Qcx.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _.
refine(YiIg x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w
Mu Rx Lu Hash Q Before ltac:(lia)_ Slot T K V Body).
exact(Ymb Qcx.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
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
rewrite<-Zero;unfold Yj;apply Mem;
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite Yq by lia;lia.
Qed.
End QcQT.

Module QcQU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjB QQ Qac QaS Qqe QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiIn {F}(en sn mid:state 64 F):
mapped en ->Yl sn=Yl en ->
evaluate(Ycr,sn)=(None,mid) ->
memaddrs mid=memaddrs en/\
forall low,YaJ low(globals en) ->YaJ low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite<-(f_equal globals Eq:globals sn=globals en)in A.
refine(YU5 Ycr sn mid low _(proj1 Ms)_ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End QcQU.

Module QcQV.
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
Import QcQC QcQ4 QcPy QeN Qkm QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiIo(en mid:T)parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
(forall p r,List.In(p,r)rest ->forall b len,Yev mid p b len ->Yev en p b len) ->
Y5N en parent prev rest bs tx msg fence first ->
YiIE en bs tx msg fence first ->
Y5N mid parent prev rest bs tx msg fence first/\
YiIE mid bs tx msg fence first.
Proof.
intros(Full& (_&_&Keep&_) &Pass&_)Back((owns&R&Seg) &Log) (X&RX&Bs&Tx&Msg).
destruct(YiHV en mid parent prev Full Keep)as(H&Slot&Tab&Vec).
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
refine(YBJ en mid parent tab b len Pub H _ Part).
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
End QcQV.

Module QcQW.
Import QQO.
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
Import QbU Qao QN QT QJ Qaf Qax Q4A QjD Qa2 QaF.

Import Qce QadP Qcx Qpt.
Local Opaque evaluate Yi.
Local Example finish_lexical_closure:
forallb(YaG YdEb YmA)(functions guestAst)=true/\
forallb(YaG(fun _=>false)YmA)(functions guestAst)=true/\
excludes_site(fun _=>false)YmA Qcx.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiIp {F}(en s:state 64 F):
code en=Yi ->reached Qcx.finish_body en Yd4 s ->
lreach Qcx.finish_body en Yd4 s.
Proof.
intros C At;destruct finish_lexical_closure as(M&G&R).
exact(YMG _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcQW.

Module QcQX.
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
Import QYE Qqp Qdg Qk8 QY QU Qcx Qpt Qm0 QZ Qap QbY QaF QaO QQ QOb Qxx Qd4 Qrj QwB Qcg QJ Qac QcQW QN Qa2 Qba Qd8 QIg Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiIq {F}(en:state 64 F)child parent:=
YpF en child/\
(forall ds a,lreach Qcx.finish_body en Yd4 ds ->memory ds=memory en ->
evaluate(Ydd,ds)=(None,a) ->
parent_fields ds a parent/\exists hp,Yo a hp/\w2n hp<=scratchStart).

Definition YiIr {F}(en:state 64 F)parent:=
Ygq en parent/\Yj en parent 216=panSem.Word(n2w 0) /\
exists hp,Yo en hp/\w2n hp<=scratchStart.

Lemma YiIs {F}(start x en:state 64 F)child rec parent prev rest hp:
YbR start x ->YaK x child rec((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->YH parent ->w2n child<=w2n parent ->
Yo x hp ->w2n hp<=scratchStart ->Yj4 x en ->
YiIr en parent.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&Park&_)
(A&B&Ch) (Zero&_)Fr Above Ptr Limit(High&Keys&_&Grow).
pose proof(proj1 Ex)as(E&R&_&Pl).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply High;change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(YfU4 x en child parent prev rest Pl Above Pk _ _)).
+intros i I;apply Copy;cbn in I;lia.
+intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow(w2n hp) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit))))as(h&H&_&L).
exists h;exact(conj H L).
Qed.

Lemma YiIt {F}(en s v:state 64 F)child parent prev p empty:
mapped en ->mapped s ->reached Qcx.finish_body en Yd4 s ->
YH child ->YH parent ->w2n child<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl s=Yl(Yfj en parent prev) ->
YiIr en parent ->YiIq en child parent ->
(p=Yjx \/p=Yk0) ->evaluate(p,s)=(None,v) ->
forall i,YmJ i ->Yj v parent i=Yj s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame(Pl&Zero&hp&Ptr&Lim) (Ready&Merge)Which Run.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal(@memaddrs _ _)Frame).
assert(Byte:be s=be en)by exact(f_equal(@be _ _)Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal(@globals _ _)Frame:globals s=globals(Yfj en parent prev)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:Ya3 s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b&h&cap&fp&top&P).
exists b,h,cap,fp,top;unfold Yj;rewrite Mem,!K by discriminate;exact P. }
assert(Room:YqZ s parent prev)by(left;unfold Yj;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:Yo s hp)by(unfold Yo;rewrite K by discriminate;exact Ptr).
refine(YfTx s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(Yftz s a child parent Ms Ch Fc Fr Above(Y8a en s child Mem Dom Byte Ready)Call).
- refine(YfTy s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a(YiIp en s(proj1 M)At)Mem Call).
Qed.
End QcQX.

Module QcQY.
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
Import QcQR Qbz9 QbzA QY Qap QfN QOb Qd4 QwB Qac QcQV QcQX QcQC QcQ4 QcQB Qy3 Qkm QN Qba.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition deposit_effect {F}(en mid:state 64 F)child parent prev rest bs tx msg fence first:=
YiIh en mid child/\
pop_transfer en mid parent prev rest bs tx msg fence first/\
forall p r,List.In(p,r)rest ->forall b len,Yev mid p b len ->Yev en p b len.

Lemma YiIu(en mid x:S)child parent prev rest bs tx msg fence first:
YH child ->YH parent ->w2n child+280<=w2n parent ->
deposit_effect en mid child parent prev rest bs tx msg fence first ->
Yl x=Yl(Yfj mid parent prev) ->
YiIr en parent ->Yiq en parent ->YFC en parent prev ->
Y5N en parent prev rest bs tx msg fence first ->YiIE en bs tx msg fence first ->
Yiq x parent/\YFC x parent prev/\Yct x parent prev/\
Ygq x parent/\Yj x parent 216=panSem.Word(n2w 0) /\
Y5N x parent prev rest bs tx msg fence first/\YiIC x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap((High&Keys) &Transfer&Back)Eq((b&sp&cap&fp&top&W) &Z&_)Fit Log Res Roots.
destruct(YiIo en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm&Root).
destruct(YiIG mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx&Own).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->Yj x parent i=Yj en parent i).
{ intros i I;unfold Yj;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold Yiq,Ybi;rewrite !Keep by lia;exact Fit|split].
- refine(YhMS en x parent prev _ Log);intros;apply Keep;lia.
- split.
+refine(Ynl en x parent prev Full(eq_trans(f_equal memaddrs Eq)D)_ _).
*intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Eq:globals x=globals(Yfj mid parent prev)).
cbn[Yfj set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
*intros;rewrite Mem;now apply Cells.
+refine(conj _(conj(eq_trans(Keep 216 ltac:(lia))Z)(conj Rx(Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(Yfj mid parent prev)).
cbn[Yfj set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
Qed.
End QcQY.

Module QcQZ.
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
Import QaA Qgd Qb6 Qbfp QOb Qfv Qkz Qac QRv QaI QN Qaz QaQ Qad Qcp Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YiIv {F}(en:state 64 F)bs tx msg fence first:=
exists pl rows n bo arr log builder,Yet en bs pl rows n bo arr tx log builder msg fence first.

Lemma YiIw(en x:S)parent prev bs pl rows n bo arr tx log builder msg fence first:
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yaw en ->w2n(YE bs)+59<=w2n tx ->
Yl x=Yl(Yfj en parent prev) ->
YiIv x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=Yfj en parent prev).
assert(U:Yaw u).
{ intros b t B T;unfold u,Yfj in B,T;cbn[set_global set_globals globals]in B,T;
rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order&Fields&Block).
assert(Keep:forall h,Yo en h ->Yo u h).
{ intros h H;unfold Yo,u,Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h&r&H&Slot&Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(YhG en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h&r&H&Slot&Tr&W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(YhG en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=YS bs pl rows n bo arr tx log builder fence first).
exact(Ya1 u x bs tx msg fence first Eq O
(proj1(YglN en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(YvE x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yce u x Eq U)Gap).
- split.
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End QcQZ.

Module QcQa.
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

Import Parameters.
Import SourceSemantics.
Import QbbO Qb6 Qbz9 QbzA QY Qap QfN QaF QQ QwB Qcg QcQ7 QcQ8 QcQ9 QcQ3 QcQ6 Qy3 Qkm QN Qba QbbN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Lemma YiIx(x s t:S)ev rec rest r hp:
mapped s ->YH ev ->Ya3 s ev rec ->
Yo s hp ->w2n hp<=scratchStart ->
Yiq s ev ->YFC s ev rec ->Yct s ev rec ->
YiI6 x s rest ->
(forall p q,List.In(p,q)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart) ->
evaluate(YIm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YR8 x s t ev rest/\forall bs tx msg fence first,Yb6 s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZi s t r ev empty(proj1 M)Act Emp Run Flow M)
as(u&z&Mu&G&Du&Bu&Clear&Push&End).
assert(Slots:forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J;apply YfTT;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:Ya3 u ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:Yiq u ev)by(unfold Yiq,Ybi in*;rewrite !Slots by tauto;exact Fit).
assert(Lu:YFC u ev rec)by(refine(YhMS s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(YiHx s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(YiI0 ev rec a i Fr A);cbn in I;lia. }
pose proof(YiI3 x s u ev rec rest hp Fr Full Ptr Hi Old(YiHz s u ev rec Pre))as Span.
destruct(YiI5 x s u z[Var Local(strlit "av")]ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)
as(Heap& (D&Grow&W&Park) &Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold YR8;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z),
(f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(YeL s z t);[apply(YeL s u z)|].
+exact(proj2(proj2(proj2 Pre))_ _ _ _ _).
+apply Pass.
+exact(Ya1 z t _ _ _ _ _ End).
Qed.
End QcQa.

Module QcQb.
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
Import Qb6 QHg QbzE Qbal QyU QU QBj QUs QvX Qm0 Qap QfN Qn5 QRG QQ Qxx QwB QcQa QcQA QcQ9 QcQ3 QeN Qkm QN Qaq Qb9g QbbN Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiIy(s c:T)child ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YZH s ev rec ->Yct s ev rec ->
Ycp s bs tx msg fence first[(ev,rec)] ->YjH s bs tx msg fence first ev ->
evaluate(Ydd,s)=(None,c) ->
Yj c msg 32=Yj s msg 32/\YZH c ev rec/\Yct c ev rec/\
exists hp stop,Yo s hp/\Yo c stop/\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(YAI s _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
destruct(Yf8M s c h M Ptr Al Limit Run)as(stop&H&_&Span).
change(w2n h<=scratchStart)in Limit.
destruct(Yg0l s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia)Space)
as(Log&Base).
pose proof(YgXj s c child ev rec bs pl rows n bo arr tx log builder msg fence first[(ev,rec)]
Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold Yj;apply W;left;left;left;left;right;right;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(YhMb s c ev rec h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(YiI9 s c ev rec Ready(pre_keys Ydd s c None(proj1 M)ltac:(cbn;tauto)Run)_ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.

Lemma YiIz(s t:T)p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YZH s ev rec ->Yct s ev rec ->
Ycp s bs tx msg fence first((ev,rec)::rest) ->YjH s bs tx msg fence first ev ->
(p=Yk0 \/p=Yzi) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t msg 32=Yj s msg 32/\YiHi s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full(owns&R&Seg)Space Which Run Flow.
assert(Arms:exists tail,p=Seq Ydd tail/\(tail=Yt3 \/tail=YIm)).
{ destruct Which as[->| ->];[exists Yt3|exists YIm];split;auto;reflexivity. }
destruct Arms as(tail& -> &Cases).
destruct(Ypr Ydd tail _ _ _
ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto)
(proj1 M)Run Flow)as(c&Merge&Tail).
assert(Chain:Ycp s bs tx msg fence first[(ev,rec)]).
{ exists owns;split;[exact R|];intros p q[Eq|[]];apply(Seg p q);now left. }
destruct(YiIy s c child ev rec bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain Space Merge)as(Target& (St&Fit&Log&Zero) &Fc&hp&top&Ptr&H&Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,Yev s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h&_&_&_&Hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:YiI6 s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold YB in A.
exists top;split;[exact H|change(w2n Yz)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,Yev s p b len ->w2n b+len<=scratchStart)
by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(YQ _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\YR8 s c t ev rest/\forall bs tx msg fence first,Yb6 c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(YiI7 s c t Yt3 ev rec rest r top(or_intror eq_refl)
Mc Fr Low Room St H(proj2 Span)Zero Fit Log Fc Old Roof Tail Flow).
- exact(YiIx s c t ev rec rest r top Mc Fr St H(proj2 Span)Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap&End&Pass).
split.
{ pose proof R as(h&_&_&_&P&_&_&_&_&_&MF&FH&_).
unfold Yo in P;rewrite Ptr in P;injection P as<-.
rewrite<-Target;unfold Yj;apply Heap;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _(conj End(conj _(Pass _ _ _ _ _)))))))).
- unfold YR8;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End QcQb.

Module QcQc.
Import Qa2 Qce.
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
Import QY QU QN5 QjB Qcx Qpt QcA QcZ Qpe QOb QJ Qac Qbz QN.
Open Scope N_scope.


Local Opaque evaluate.


Import alignment.
Local Opaque Yi.


Lemma YiJ0 {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:
r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x/\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
 
Theorem YiJ1 {F} (s t:state 64 F)child rec parent previous msg result:
code s=Yi ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
YiQ s rec parent previous(n2w 2)msg ->
evaluate(finish_body,s)=(Some result,t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->
exists en mid,lreach finish_body s Ycr en/\ Yl en=Yl s/\
Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")msg/\
evaluate(Ycr,en)=(None,mid) /\
Yj mid rec 8=panSem.Word previous/\
exists u last,reached finish_body s Yd4 u/\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg/\
Yl u=Yl(Yfj mid parent previous) /\
evaluate(Yd4,u)=(Some result,last) /\ Yl last=Yl t/\
Ya u(strlit "child_mark")(Yaa(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Yaa(memory s)rec 56).
Proof.
intros Code Flow Rec Child(Parent&Prev&Kind&Msg)E Out.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
pose proof(Qa2.lr0 finish_body s)as Path.
destruct(YiJ0 _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YiJ0 _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YiJ0 _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YiJ0 _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YEn st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybp s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybp s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybp s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybp s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YiJ0 _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Site:lreach finish_body s Ycr entry)by(exact(lrs _ _ _ _ _ _ Path(l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with Ycr in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(Ycr,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v& ->)|(v& ->)].
- exact(YbM8 _ creation_prefix_returns _ _ _ Pre).
- exact(Yf3U entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).

pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylt(strlit "rec")Ycr eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylt(strlit "parent")Ycr eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbNV _ _ _ rest mid _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbNV _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].

destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>
pose proof(proj2(Yb6E ds last _(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Code)Dispatch))as G;
assert(DoneFrame:Yl t=Yl last)by congruence;pose proof(f_equal(@globals 64 _)DoneFrame:globals t=globals last)as DoneG;
rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>
exact(Ymk _ _ _ _(QU.Ybd ps _ _(n2w 8)Rm)Read)end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];
lazymatch goal with|- FLOOKUP _ ?key=_=>
rewrite(Ylt key Ycr eq_refl _ _ _ Pre I)end;
unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcQc.

Module QcQd.
Import Qa2 Qbz QbQt.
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
Import QcQc QY QU QRn QjB Qcx Qpt QcZ QaF QQ QOb Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiJ2 {F}(en s:state 64 F)child rec parent prev(kind:word 64)message:=
(kind<>n2w 2/\Yl s=Yl(Yfj en parent prev) /\
Ya s(strlit "out_start")(Yaa(memory en)rec 72) /\
Ya s(strlit "out_size")(Yaa(memory en)rec 80)) \/
(kind=n2w 2/\exists sn mid,
lreach Qcx.finish_body en Ycr sn/\Yl sn=Yl en/\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\
evaluate(Ycr,sn)=(None,mid) /\Yj mid rec 8=panSem.Word prev/\
Yl s=Yl(Yfj mid parent prev)).

Lemma YiJ3(x s:S)parent prev empty:
Yl s=Yl(Yfj x parent prev) ->
FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(Yfj x parent prev)).
cbn[Yfj set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.

Lemma YiJ4(en z:S)child rec parent prev kind message result empty:
mapped en ->YF en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YiQ en rec parent prev kind message ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
exists s last,reached Qcx.finish_body en Yd4 s/\
YF s parent/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
Ya s(strlit "child")child/\Ya s(strlit "kind")kind/\Ya s(strlit "msg")message/\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\
YiJ2 en s child rec parent prev kind message/\
evaluate(Yd4,s)=(Some result,last) /\Yl last=Yl z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YiJ1 en z child rec parent prev message result(proj1 M)Flow R A Link Run Keep)
as(sn&mid&Path&Eq&K&Ch&Msg&Body&Slot&s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+apply(YiJ3 mid s parent prev empty Frame).
rewrite(Ye0r sn mid None(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ Path)))Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAE en z child rec parent prev kind message result OK R A Link NC Run)
as(s&last&At&Ev&Cur&C&Kind&Name&Frame&Call&End&_&_&_&_&Off&Size&_).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj
(YiJ3 en s parent prev empty Frame Empty)(conj(or_introl(conj NC(conj Frame(conj Off Size))))(conj Call End))))))))).
Qed.
End QcQd.

Module QcQe.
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
Import QkP Qb6 Qbfp QEk QY QDa QOb QsJ Qac QcQ3 QaS Qkm QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YiJ5(en x v:T)child parent prev rest bs tx msg fence first:
Yl x=Yl(Yfj en parent prev) ->
YiHi x v child parent prev rest bs tx msg fence first ->
YiHi en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,YaJ low(globals en) ->YaJ low(globals x)).
{ intros low(h&Ptr&Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(Yfj en parent prev)).
cbn[Yfj set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,YeP x t bs tx msg fence first ->YeP en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(Ya1 _ _ bs tx msg fence first Frame).
exact(proj1(YglN en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,Yev en p b len ->Yev x p b len).
{ unfold Yev,Yj;now rewrite Mem. }
assert(Span:forall u,YR8 x x u parent rest ->YR8 en en u parent rest).
{ intros u(D&Grow&Words&Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite<-Mem;apply Words.
unfold Yec,YxS,YP2,Yj;now rewrite Mem.
- intros p r I b len L q Q;rewrite<-Mem;exact(Park p r I b len(Rel p b len L)q Q). }
destruct Paths as[(H&R)|(u&z&pl&rows&n&bo&arr&log&builder&M&C&Idx&Run&H& (D&G&W&P) &R&Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _(conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len(Rel p b len L))))).
Qed.
End QcQe.

Module QcQf.
Import QcQY QcQZ QcQC Qba Qbz9 QbzA.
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
Import QRN QkP QHg Qk8 Qb8 QY QU QUs Qap QfN QaF QQ QOb Qxx Qfv Qd4 Qrj Qac QcQA QcQX QcQ4 QcQb QcQB QcQ3 QcQd QcQe Qy3 QeN Qkm QaR QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YiJ6 {F}(en x:state 64 F) (kind:word 64) (p:prog 64)
child parent prev(rest:list(word 64*word 64))bs tx msg fence first:=
kind=n2w 2 ->exists mid,Yl x=Yl(Yfj mid parent prev) /\
Yj mid msg 32=Yj en msg 32/\
deposit_effect en mid child parent prev rest bs tx msg fence first/\
((p=Yjx/\YpF mid child/\Ybg mid child msg) \/
((p=Yk0 \/p=Yzi) /\YiIv x bs tx msg fence first)).

Lemma YiJ7(en s x v:S)child rec parent prev rest bs tx msg fence first kind message empty p o:
mapped x ->YH child ->YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
YiJ2 en s child rec parent prev kind message ->Yl x=Yl s ->
Ya x(strlit "child")child ->YiIr en parent ->YiIq en child parent ->
(p=Yjx \/p=Yk0 \/p=Yzi) ->
evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Yiq en parent ->YFC en parent prev ->Yct en parent prev ->
Y5N en parent prev rest bs tx msg fence first ->YiIE en bs tx msg fence first ->
Ybg en child msg ->
(forall u:S,Yl u=Yl(Yfj en parent prev) ->YiIv u bs tx msg fence first) ->
YiJ6 en x kind p child parent prev rest bs tx msg fence first ->
Yj v msg 32=Yj en msg 32/\YiHi en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow
Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,Yl x=Yl(Yfj mid parent prev) /\
Yj mid msg 32=Yj en msg 32/\
deposit_effect en mid child parent prev rest bs tx msg fence first/\
((p=Yjx/\YpF mid child/\Ybg mid child msg) \/
((p=Yk0 \/p=Yzi) /\YiIv x bs tx msg fence first))).
{ destruct Switch as[(_&A&_)|(K&_)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x(eq_trans Eq A)))]. }
destruct Middle as(mid&Sw&Target&Effect&Arms).
destruct(YiIu en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit&Log&Full&Pl&Zero& (Chain&Space) &Owned).
assert(Ready:YZH x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YF in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YF;now rewrite G. }
assert(Body:Yj v msg 32=Yj x msg 32/\YiHi x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad&R&L)|(Good&Success)].
- pose proof(Ynu mid x child msg(f_equal memory Sw)L)as Links.
pose proof(Y8a mid x child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_& (hp&_&_&_&Ptr&_&Hi&_) &_).
subst p;exact(YiID x v child parent prev rest o hp bs tx msg fence first
M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl&rows&n&bo&arr&log&builder&H).
exact(YiIz x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch(conj(proj1 Ready)H)Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final&Body).
split;[rewrite Final,<-Target;unfold Yj;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(YiHn en mid v child parent prev rest bs tx msg fence first(proj1(proj2 Effect))
(YiJ5 mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End QcQf.

Module QcQg.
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
Import Qa3 QvX QZ Qap QbU Qbu QaF QQ QJ QcQ6 QoA QN QRa QbX.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:Ypk Yi0=true.
Proof. vm_compute;reflexivity. Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yr9)Yx5=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi0)Yx5=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YiJ8(s t:S)ev rec r:
mapped s ->YH ev ->YF s ev ->
evaluate(Yi0,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeW Yi0 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBA _ _ _ _ _ _(proj1 M)Ev(YyU _ _ Glob)(Ywf _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgR Yi0 s a(proj1 M)Safe(Yi0,s)(reached_root _ _)release_writes_checked r t Run). }
refine(YiHx s t ev rec Dom Be _ _).
- intros k I;exact(YbG _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ I)s t _(proj1 M)Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.

Lemma YiJ9(s t:S)ev rec:
mapped s ->w2n rec+104<=w2n ev ->YwQ s scratchStart(w2n rec) ->
evaluate(Yr9,s)=(None,t) ->YH ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YiHx s t ev rec Dom Be _ _).
- intros k I;exact(YbG _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)s t _(proj1 M)Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(Ydft s t scratchStart(w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcQg.

Module QcQh.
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
Import QbwO QY QyU Qah QU QUs Qce Qcx Qpt QvX Qm0 Qap QaF QJB QQ Qxx Qrj QJ Qac QcQ5 QcQg QcQ6 QN Qy8 QRa QcK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YiJA(en s last:S)result parent prev kind child empty:
mapped s ->YF s parent ->
Ya s(strlit "kind")kind ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
reached Qcx.finish_body en Yd4 s ->
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Yd4,s)=(Some result,last) ->
(kind<>n2w 2 ->forall p v,(p=Yjx \/p=Yk0) ->
evaluate(p,s)=(None,v) ->YwQ v scratchStart(w2n prev)) ->
exists p x v o,Yl x=Yl s/\Ya x(strlit "child")child/\
((kind=n2w 2/\((Yj s child 160<>panSem.Word(n2w 0) /\p=Yjx) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzi))) \/
(kind<>n2w 2/\x=s/\(p=Yjx \/p=Yk0))) /\
reached Qcx.finish_body en p x/\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(Yi1,s)=(r,t) /\
((r=None/\evaluate(Yi0,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi1 Yi0,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi1,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yio Yi1 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymp Yi0 ltac:(unfold Yma;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }

assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> &Release&_)|(_& -> &_)].
- assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yi1,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YiJ8 t last parent prev _(YQ _ _ _ _ Prefix M)Fr Ev Release).
- exact(YiHv last last parent prev Fr Low Gap(YiHs last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YhHw Qcx.finish_body en s t child empty r At K Child Empty Run Flow)
as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(YiHw v t last parent prev(YiHv v t parent prev Fr Low Gap(YiHs v t parent prev Frame))Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi1 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNY _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=Yjx \/p=Yk0) /\reached Qcx.finish_body en p s/\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yjx;split;[now left|];split;assumption.
- exists Yk0;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Site&Arm).

exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Site&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Ymp Yr9 ltac:(unfold Yma;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj(or_introl eq_refl)_)))))).
exact(YiHw u t last parent prev(YiJ9 u t parent prev(YQ _ _ _ _ Pick M)Gap(Range p u Which Arm)Run Fr)Tail).
Qed.
End QcQh.

Module QcQi.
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
Import Qqp Qdg QY Qah QU Qce QZ Qap QbY QaF Qpe QaO QQ QOb Qxx Qrj Qac Qbz Q3k QN QRa Qba Qd8 QIg Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example arms_keep_ev:keeps_key(strlit "ev")YmA Yjx=true/\keeps_key(strlit "ev")YmA Yk0=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YiJB {F}(en:state 64 F)parent prev rec:=
buffer_below_rec en parent prev/\
(Yaa(memory en)rec 80=n2w 0 \/
w2n(Yaa(memory en)rec 72)+w2n(Yaa(memory en)rec 80)<=w2n(Yaa(memory en)parent 32)).

Lemma YiJC {F}(start x en:state 64 F)child rec parent prev rest:
YbR start x ->YaK x child rec((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->
YH parent ->Yj4 x en ->YiJB en parent prev rec.
Proof.
intros(c&r&fs&root&stack&Ex&Nested&Chain&_&_&_&upper&Ptr&Buffers)
(A&B&Ch) (_&_&Window)Low Fr(High&_).
pose proof(proj1 Ex)as(E&R&_).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(Yg0v _ _ _ _ _ _ _ Buffers)as(Lo&Size&Fit&Top&_).
destruct Ex as((_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&_&P&_&Le&End) &_).
rewrite P in Ptr;injection Ptr as<-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor&Roof&_).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_&ChildEnd&_);change scratchEnd with 2965299200 in ChildEnd.
change(w2n Yz)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->
Yaa(memory en)p i=Yaa(memory x)p i).
{ intros p i H I;unfold Yaa;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YiJB,buffer_below_rec;rewrite !Keep by(auto||lia);split;[lia|exact Window].
Qed.

Lemma YiJD {F}(en s v:state 64 F)parent prev rec p:
mapped s ->YH parent ->YF s parent ->
YiJB en parent prev rec ->Yl s=Yl(Yfj en parent prev) ->
Ya s(strlit "out_start")(Yaa(memory en)rec 72) ->
Ya s(strlit "out_size")(Yaa(memory en)rec 80) ->
(p=Yjx \/p=Yk0) ->evaluate(p,s)=(None,v) ->
(forall i,YmJ i ->Yj v parent i=Yj s parent i) ->
YwQ v scratchStart(w2n prev).
Proof.
intros M Fr Act(Below&Window)Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Eq).
assert(Fields:forall i,YmJ i ->Yj v parent i=Yj en parent i)
by(intros i I;rewrite(Bv i I);unfold Yj;now rewrite Mem).
pose proof(YQ _ _ _ _ Arm M)as Mv.
assert(Ev:YF v parent).
{ unfold YF in*;rewrite<-Act.
destruct Which as[->| ->];[exact(Yap _ _(proj1 active_writer_table)(Yjx,s)(proj1 M)(proj1 arms_keep_ev)None v Arm)
|exact(Yap _ _(proj1 active_writer_table)(Yk0,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(Ylt key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(YfU2 v parent prev(Yaa(memory en)rec 80) (Yaa(memory en)rec 72)Mv Fr Ev(YfU0 en v parent prev Fields Below)).
+unfold Ya;rewrite Words by auto;exact Size.
+unfold Ya;rewrite Words by auto;exact Off.

+destruct Window as[Z|Fit];[now left|right;right].
unfold Yaa;unfold Yj in Fields;rewrite Fields by(unfold YmJ;auto);exact Fit.
Qed.
End QcQi.

Module QcQj.
Import Qa2 QcQR QcQU Qkm Qaq QkP Qct QcQY Qk8 QjB QcQZ Qb8 QOb QcQC Qy3 Qbz9 QfN QcQf.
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
Import Qyn QY QU QUs Qcx Qpt QcZ Qap QbY QaF QQ Qxx Qrj Qab QJ Qac QcQ5 QcQh QcQX QcQi QcQ3 QcQd QcQ6 QN QRa.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiJE {F}(en z:state 64 F)child rec parent prev rest bs tx msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YiQ en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
Yj mid msg 32=Yj en msg 32/\
(YiIh en mid child/\
YeP en mid bs tx msg fence first/\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->
forall a,YB b len a ->memory mid a=memory en a)) /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Ybg mid child msg) /\
(Yj mid child 160=panSem.Word(n2w 0) ->Yaw mid).

Lemma YiJF(en z:S)child rec parent prev rest bs tx msg fence first result empty:
mapped en ->YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
YH child ->w2n child+280<=w2n parent ->YiIr en parent ->YiIq en child parent ->
Yiq en parent ->YFC en parent prev ->Yct en parent prev ->
Y5N en parent prev rest bs tx msg fence first ->YiIE en bs tx msg fence first ->
Ybg en child msg ->
(forall u:S,Yl u=Yl(Yfj en parent prev) ->YiIv u bs tx msg fence first) ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
YH p/\w2n child+280<=w2n r/\Yct en p r) ->
(forall mid:S,YeP en mid bs tx msg fence first ->Yaw mid ->
forall u:S,Yl u=Yl(Yfj mid parent prev) ->YiIv u bs tx msg fence first) ->
(forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->evaluate(Ycr,sn)=(None,mid) ->YpF mid child) ->
YiJB en parent prev rec ->
YiJE en z child rec parent prev rest bs tx msg fence first ->
exists v,(Yj v msg 32=Yj en msg 32/\YiHi en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A&R&Sp).
assert(Link:exists kind message,YiQ en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct(YiJ4 en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)
as(s&last&At&Ev&Cur&Ch&K&Msg&E&Switch&Call&End).
assert(Window:kind<>n2w 2 ->forall p v,(p=Yjx \/p=Yk0) ->
evaluate(p,s)=(None,v) ->YwQ v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_&Eq&Off&Size)|(Bad&_)];[|contradiction].
exact(YiJD en s v parent prev rec p(path_mapped _ _ _ _ M At)Fr Ev Output Eq Off Size
Which Done(YiIt en s v child parent prev p empty M(path_mapped _ _ _ _ M At)At Fc Fr ltac:(lia)Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(YiJA en s last result parent prev kind child empty(path_mapped _ _ _ _ M At)
Ev K Ch E At Fr Low Gap Flow Call Window)as(p&x&v&o&Eq&C&CaseP&Path&Body&Out&Tail).
assert(Which:p=Yjx \/p=Yk0 \/p=Yzi)by tauto.
exists v;split.
{ exact(YiJ7 en s x v child rec parent prev rest bs tx msg fence first kind message empty p o
(path_mapped _ _ _ _ M Path)Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0
ltac:(intro Two;subst kind;
destruct Switch as[(Ne&_)|(_&sn&mid&Path0&F&K0&Ch0&Msg0&Pre&Saved&Sw)];
[exact(False_rect _(Ne eq_refl))|];
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(Target& (High&Pass&Park) &Fail&Success);
destruct(YiIn en sn mid M F Pre)as(Dom&Grow);
pose proof(conj High(YiIj en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;
exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];
assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid));
destruct CaseP as[(_& [(NZ&Bad)|(Zero&Good)])|(Ne&_)];
[left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite<-E160]]
|right;split;[now right|apply(Lookup mid Pass);[apply Success;now rewrite<-E160|exact(eq_trans Eq Sw)]]
|exact(False_rect _(Ne eq_refl))])). }
exact(YiHw v last z parent prev Tail
(YiHv last z parent prev Fr Low Gap(YiHs last z parent prev(eq_sym End)))).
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
Import Qbfv Q5J Q7a Qb8 QY QZ Qap QCo QmS QaR QN Qaq Qad Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiJG(s t:T)child bs tx msg fence first owns:
YH child ->YMH s t child ->
Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns/\
(forall b len,owns b len ->forall a,YB b len a ->memory t a=memory s a) /\
(Yaw s ->Yaw t) /\
(Ybg s child msg ->Ybg t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G&D&B&Outside).
pose proof(Y74 _ _ _ Fc Change)as W.
pose proof R as(h&_&_&_&H&Al&Max&_&_&_&Msg&Top&_&_&_&_&_&_&_&Fit).
split;[exact(YiS s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a(_&End);destruct(Fit _ _ O)as(_&_&Bound);apply W;lia.
- split.
+refine(Yty s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+assert(Safe:Yglw s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(Y73 s t child child Safe Fc(or_introl eq_refl)msg _).
intros i I;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcQk.

Module QcQl.
Import Qb8h Qb8 Qak QY QcK4 QaF.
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
Import Qgd Qb4H Qb8f Qb6 Qqp Qar Qd1 QU QdC QSD Qayc Qxw Qap QbY QkU QQ Qzg Qac Qb8g QlZ QcQ4 QcQ3 Qkm Qjh QN Qad Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiJH(e last:T):
witer journal_guard journal_body e last ->
last=e \/exists snap count,Ya e(strlit "snap")snap/\
FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(YapJ e v Guard Nonzero)|exact Done].
Qed.

Theorem YiJI(start x mid ep en:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->YaK x child rec((parent,prev)::rest) ->
Yuw start x ->YrT x bs tx msg fence first ->
YH parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->YH p) ->
Yaw x ->YbM bs tx log bo arr floor ->
Yl mid=Yl x ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->
(forall snap count,Yj x child 160<>panSem.Word(n2w 0) ->
Yj x rec 24=panSem.Word snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev x p b len ->
YFk x tx log b len)) ->
Yj en msg 32=Yj x msg 32/\Yaw en/\
Yb6 x en bs tx msg fence first/\
(YH child ->Ybg x child msg ->Ybg en child msg) /\
Yj4 x en/\
pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:Yl en=Yl x ->Yj en msg 32=Yj x msg 32/\Yaw en/\
Yb6 x en bs tx msg fence first/\
(YH child ->Ybg x child msg ->Ybg en child msg) /\
Yj4 x en/\
pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold Yj;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(Yce x en Eq Links)|].
split;[exact(Ya1 x en _ _ _ _ _ Eq)|].
split;[intros _;exact(Ynu x en child msg(f_equal memory Eq))|].
split;[exact(Ymx x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
refine(YiHo x en parent prev rest bs tx msg fence first Fr Low
(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older
(Ymx x en Eq)(Ya1 x en _ _ _ _ _ Eq)_).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(classical_dec(Yj x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:YF mid child)by(unfold YF;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:Yj mid child 160=panSem.Word(n2w 0))by(unfold Yj;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(Yhzy mid ep child(proj1 Mm)Act Flag Call);exact Mid. }
destruct(Y9k mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:Yl e=Yl x)by(now rewrite Fe,Mid).
assert(Ye:Yl en=Yl last)by(now rewrite End,Fl).
destruct(YiJH e last W)as[Eq|(snap&count&S&N&Lt)].
+apply Frame;now rewrite Ye,Eq,Xe.
+unfold Ya in Snap,S;rewrite Snap in S;injection S as<-.
change(eval mid Yea5=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))
by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(Ymk _ _ _ _(Ydx mid _ rec 24 Cur)Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Xe Links)Bounds
(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)W)
as(_&LastLinks&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj en msg 32=Yj last msg 32).
exact(Yf41 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first
(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)Groups 32 ltac:(lia)). }
split;[exact(Yce last en Ye LastLinks)|].
split;[exact(YeL x e en _ _ _ _ _(Ya1 x e _ _ _ _ _ Xe)
(YeL e last en _ _ _ _ _ Move(Ya1 last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(Ynu last en child msg(f_equal memory Ye)).
exact(Yf42 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)High Groups Fc
(Ynu x e child msg(f_equal memory Xe)L)). }
split;[exact(Yoy x e en(Ymx x e Xe)(Yoy e last en High(Ymx last en Ye)))|].
refine(YiHp start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older
(Yoy x e en(Ymx x e Xe)(Yoy e last en High(Ymx last en Ye)))
(YeL x e en _ _ _ _ _(Ya1 x e _ _ _ _ _ Xe)
(YeL e last en _ _ _ _ _ Move(Ya1 last en _ _ _ _ _ Ye)))_ _).
*apply(Yeta x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,Yo e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold Yo in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound(Qb4H.YetX x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
*intros p r Old b len Part.
destruct Live as(rn&prior&L&R).
destruct Own as(owns&Rt&Seg).
exact(Yf3w x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn(ex_intro _ L R))Rt
(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)) (Sep p r Old b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QcQl.

Module QcQm.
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
Import Qgd QbWX Qb4H Qb8f Qb6 Qqp Qbyz Qar Qb8 QY QU QdC QjB Qxw Qxs Qap QkU QQ Qac Qb8g QcQl Qb8h QeN Qkm Qjh QN Qad Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QaR Qaq.
Lemma YiJJ(origin x e last y:T)bs pl rows n bo arr tx log buf address msg fence first(frames:list(word 64*word 64)):
Yl e=Yl x ->Yl y=Yl last ->
YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(exists owns,Y7 x bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->owns b len) ->
YIr e last log ->
(forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->YFk x tx log b len) ->
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->
forall q,YB b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live(owns&R&Seg)Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(YetI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof(Yf3w x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False)L R O(Sep p r I b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len O)as(Base&Size&Roof).
assert(Bound:forall hp,Yo e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yo in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as<-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound(Qb4H.YetX x e _ _ _ _ Xe G))q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.

Lemma YiJK(origin x y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):
mapped x ->YH child ->Yaw x ->
YbM bs tx log bo arr floor ->
Ybg x child msg -> (exists owns,Y7 x bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->owns b len) ->
(exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl y=Yl last) ->
(forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->
Yl y=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->YFk x tx log b len) ->
Yj y msg 32=Yj x msg 32/\Yj4 x y/\Yb6 x y bs tx msg fence first/\
Ybg y child msg/\(forall p r,List.In(p,r)frames ->forall b len,Yev origin p b len ->forall q,YB b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res(e&last&Xe&W&Ye)Seed.
destruct(YiJH e last W)as[Same|(snap&count&S&N&Lt)].
- assert(F:Yl y=Yl x)by(now rewrite Ye,Same,Xe).
split;[unfold Yj;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(Ymx x y F)(conj(Ya1 x y _ _ _ _ _ F)
(conj(Ynu x y child msg(f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address&Live) &Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yce x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split.
{ rewrite<-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj y msg 32=Yj last msg 32).
exact(Yf41 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(Yoy x e y(Ymx x e Xe)(Yoy e last y High(Ymx last y Ye)))|].
split;[exact(YeL x e y _ _ _ _ _(Ya1 x e _ _ _ _ _ Xe)
(YeL e last y _ _ _ _ _ Move(Ya1 last y _ _ _ _ _ Ye)))|].
split.
+apply(Ynu last y child msg(f_equal memory Ye)).
exact(Yf42 e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
Le High Groups Fc(Ynu x e child msg(f_equal memory Xe)Ch)).
+exact(YiJJ origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.

Lemma YiJL(x sn y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):
mapped x ->YH child ->Yaw x ->
YbM bs tx log bo arr floor ->
Ybg x child msg ->Ycp x bs tx msg fence first frames ->
Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Ycr,sn)=(None,y) ->
(forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->
Yl y=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yev x p b len ->YFk x tx log b len) ->
Yj y msg 32=Yj x msg 32/\Yj4 x y/\Yb6 x y bs tx msg fence first/\
Ybg y child msg/\(forall p r,List.In(p,r)frames ->YhM6 x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgOe sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns&R&Seg).
exact(YiJK x x y child bs pl rows n bo arr tx log buf msg fence first floor frames
M Fc Links Bounds Ch
(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye))))Seed).
Qed.
End QcQm.

Module QcQn.
Import Qae QZ Qbfv.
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
Import Qbfv Q3a Qb8f Q5J Q7a Qb6 Qbyz Qar Qb8 QY QT QU QN5 QdC Q7V QBF QUw Qxw Qap QaF Qpe QkU QQ Qac QcQR QcQk QcQm QeN Qkm Qjh QN Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem YiJM(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:
mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yaw s ->YbM bs tx log bo arr floor ->
Ybg s child msg ->Ycp s bs tx msg fence first frames ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl t=Yl last ->
(forall u,evaluate(YYX,h)=(None,u) ->evaluate(Yglp,u)=(None,last) ->
forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->
Yl u=Yl w ->Ya e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yev s p b len ->YFk h tx log b len) ->
Yj t msg 32=Yj s msg 32/\YiIh s t child/\Yb6 s t bs tx msg fence first/\
(forall p r,List.In(p,r)frames ->YhM6 s t p) /\
Yj t child 160<>panSem.Word(n2w 0) /\Ybg t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch(owns&R&Seg)Pre Run Caught Err Handler End Seed.
destruct(Yglr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJG s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YK6 _ _ _ _ Handler)as(u&Restore&Tail).

destruct(YiJK s h u child bs pl rows n bo arr tx log buf msg fence first floor frames
Mh Fr(Lh Links)Bounds(Chh Ch)
(ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(Ygls h u Mh Restore)(Seed u Restore Tail))as(Target&High&Move&Child&Park).
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylt _ YYX eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Yglq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YMH u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }

destruct(YiJG u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
split.
{ pose proof R as(hp&_&_&_&_&_&Lim&_&_&_&Room&Top&_).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by
(rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yz)with scratchStart in Lim;lia).
unfold Yj in Target|-*;now rewrite(Y74 _ _ _ Fr Change _ Below),Target,(Y74 _ _ _ Fr Fee _ Below). }
split.
- destruct(Ygly s h u t child Fee High Change)as(H&K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply YKY;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+intros O Q;exact(proj1(YiJG u t child bs tx msg fence first O Fr Change
(Move O(proj1(YiJG s h child bs tx msg fence first O Fr Fee Q))))).
+split.
*intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
*split;[|exact(Ct Child)].
unfold Yj;rewrite(f_equal memory End:memory t=memory last);unfold Yj in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End QcQn.

Module QcQo.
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
Import Qbfv Qb8f QY QdC Qxw QZ Qap QlS QmS QN Qas Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiJN(x y:T)child bs pl rows n bo arr tx log address builder msg fence first floor:
YH child ->YMH x y child ->YbM bs tx log bo arr floor ->
YrL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
YrL y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first/\
forall b len,YFk x tx log b len ->YFk y tx log b len.
Proof.
intros Fr C(Before&After&Bo&Arr&_)Live.
pose proof C as(G&D&B&_).
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(Y74 _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YeaC x y h h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Live _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)Before ltac:(lia)).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yo in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeaA x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Seg(Lo&Hi);symmetry;apply Keep;pose proof(YPB y h r c k Ready Seg);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcQo.

Module QcQp.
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
Import QkP Qb8f Qar Qb8 QY QU QdC QjB Qcx Qxw QcZ Qap QbY QkU QQ QwB Qac QcQj QcQR QcQm QeN Qkm Qjh QN Qaq Qa2 Qct Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiJO {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YiQ en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
(Yj en child 160=panSem.Word(n2w 0) ->
Yj mid msg 32=Yj en msg 32/\
(YiIh en mid child/\
YeP en mid bs tx msg fence first/\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->
forall a,YB b len a ->memory mid a=memory en a)) /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Ybg mid child msg) /\
(Yj mid child 160=panSem.Word(n2w 0) ->Yaw mid)) /\
(Yj en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->
Yl mid=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFk en tx log b len)).

Lemma YiJP(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->YH child ->Yaw en ->YbM bs tx log bo arr floor ->
Ybg en child msg ->Ycp en bs tx msg fence first((parent,prev)::rest) ->
YiJO en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YiJE en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(YiJL en sn mid child bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest)M Fc Links Bounds Ch Res Eq K C NZ Pre(Fail NZ))
as(Target& (High&Keys&_) &Move&Child&Park).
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
End QcQp.

Module QcQq.
Import Qkt Qwx Qwu Qaz.
Import SourceSemantics Parameters.
Import QcQT QG Qan QaI.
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
Import Qbfv Qbfw Qbfx Q3a Qb8f Qar Qb8 QY QT QU QN5 QdC QBF QjB Qcx Qxw QcZ Qap QbY QkU QQ QJ Qac QcQj QcQn QcQS QcQo QcQp QeN Qkm Qjh QN Qa2 Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiJQ {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
YiQ en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcx.finish_body en Ycr sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
(Yj en child 160=panSem.Word(n2w 0) ->

(forall d done err h last,
reached Qcx.finish_body en(Yh guestFn_create_finish)d ->
Ya d(strlit "child")child ->Ya d(strlit "msg")message ->Yl d=Yl en ->
evaluate(Yh guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->
reached Qcx.finish_body en Yf3T h ->
Yl h=Yl done ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl mid=Yl last ->
forall u,evaluate(YYX,h)=(None,u) ->evaluate(Yglp,u)=(None,last) ->
forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->
Yl u=Yl w ->Ya e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFk en tx log b len)) /\
(Yj en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->
Yl mid=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFk en tx log b len)).

Lemma YiJR(start en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->
reached QG.entry_call start Qcx.finish_body en ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
Yam en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YiIb start(clock z) ->YiIX start ->w2n(YE bs)+59<=w2n tx ->
Ybt en log ->mapped en ->YH child ->Yaw en ->YbM bs tx log bo arr floor ->
Ybg en child msg ->Ycp en bs tx msg fence first((parent,prev)::rest) ->
Yi09 bs tx msg fence first en child rec ->
YiJQ en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YiJE en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(YiJP en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean&Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(Ygm0 Qcx.finish_body en sn mid child message(Yac _ _ _ _ Path)
(proj1 M)K C Msg Z Pre)as(d&done&At&Kid&Name&Frame&Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv&Body&End)|(err&h&last&Body&Hit&Err&Caught&Handler&End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(YiIl en mid child message bs tx msg fence first((parent,prev)::rest)
M(proj1 Chain)Fc Res Links Ret(YiIm start en mid z _ child message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _
Ms Base Low HitEn Run Get Clear Gap Names(ex_intro _ floor Bounds)Fc Cursor Rt Res(Keys(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))))as(Target&H&Pass&Park&Flag&L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _(NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(Yglr en d done h child err M(proj1 Chain)F Body Caught)as(_&Fee).
assert(Keep:forall u,evaluate(YYX,h)=(None,u) ->evaluate(Yglp,u)=(None,last) ->
forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->
Yl u=Yl w ->Ya e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,YrL h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yev en p b len ->YFk h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address&Live) &Sep).
destruct(YiJN en h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fc Fee Bounds Live)as(L&Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(YiJM en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest)M Fc(proj1 Chain)Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)
as(Target&H&Pass&Park&NZ&Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _(NZ E))).
Qed.
End QcQq.

Module QcQr.
Import QyF QcP3 QlB Qdg Qwx Qwu Qu6 Qa2 QjB Qk8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA Qdg QY Qd1 QgA Qcx Qix Qdh Qc4 QaX Qbe Qap QfN QbY QaF QaO QcO QaU QaY QbB Qa4 QaL Qcm Qzg Qai Qcg QJ Qac Qpu QlZ QcQX QcQ1 QcQ3 QHC Qaa QN QG QIg Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Definition YiJS {F}(start x y:state 64 F):=
forall child rec parent prev,
YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YH child ->
forall mid ep en r z,reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached YV(dec_clock x)Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->clock y<=clock z ->
YF en child ->reached QG.entry_call start Qcx.finish_body en/\YiIq en child parent/\
forall sn post,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->evaluate(Ycr,sn)=(None,post) ->YpF post child.


Lemma YiJT input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->YbR start x ->YbS(dec_clock x)y j ->YiJS start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start Yca x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeQ x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(Yn _ _ _ _ _ _ Iter Visit)as Hit.

assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(Y0j input ctxt s0 k(cut+1)head x ep en D Layout Late H Pre On Iter Route Edge)as(_&Keys).
destruct Bx as(kid&rec&tail&root&stack&Ex&Rest).
destruct Ex as(_&_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as<-.
unfold YF in Act1,Act;rewrite Act in Act1;injection Act1 as<-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(YiEj input ctxt s0 k(cut+1)en z result c D r Layout CurEn Rlo ltac:(lia)U P Hit Body
(N.le_trans _ _ _ Low Time)Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(YiEb input ctxt s0 k(cut+1)en c D Layout ltac:(lia)Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow(N.le_trans _ _ _ Low Time))). }
Qed.
End QcQr.

Module Q7h.
Import QlB QcQr Qwx Qwu Qu6 Qa2 QjB Qk8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA Qdg QY Qd1 QgA Qcx Qix Qdh Qc4 QaX Qbe Qap QfN QbY QaF QaO QcO QaU QaY QbB Qa4 QaL Qcm Qzg Qai Qcg QJ Qac Qpu QlZ QcQX QcQ1 QcQ3 QHC Qaa QN QG QIg Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Definition YiJU {F}(start x y:state 64 F)bs tx msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
Yct x parent prev ->Yj y msg 32=Yj x msg 32/\YiHi x y child parent prev rest bs tx msg fence first.

Definition YiJV {F}(x:state 64 F):=
forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).

Definition YiJW {F}(start x y:state 64 F):=
forall child rec parent prev,
YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YH child ->
forall mid ep en r z,reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached YV(dec_clock x)Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->clock y<=clock z ->
YF en child ->reached QG.entry_call start Qcx.finish_body en/\YiIq en child parent/\
forall sn post,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->evaluate(Ycr,sn)=(None,post) ->YpF post child.

Definition YiJX(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first:=
forall x y j,QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->YbR start x ->YbS(dec_clock x)y j ->
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
(YiIb start(clock y) ->YiIX start ->YiJV x ->YiJW start x y ->YiJU start x y bs tx msg fence first) ->
Yj y msg 32=Yj x msg 32/\Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y.

Lemma YiJY input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->
(forall x,QbB.driver_prefix head x ->cut+1<=clock x ->Y8 x) ->
YiJX start head(cut+1)bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(YiHg input ctxt s0 k cut head bs tx msg fence first x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJT input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiIc input ctxt s0 k(cut+1) (clock y)D U P Low) (YiIY input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)|
(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiHk x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiHl x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
Qed.
End Q7h.

Module QcQs.
Import QcQ6.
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
Import Qb6 QbzE Q5m QPb Qap QfN QbY QRG QlZ QcQ5 QcQ3 Qkm QN Qaq Qb9g Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiJZ(x u z y:T)parent prev rest hp:
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yct u parent prev ->Yo u hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart) ->
YR8 x u z parent rest ->pop_tail z y parent prev ->
YR8 x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit(D&G&W&Park)(E&Grow&Heap&_).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _(W q Q)).
destruct(YyB u parent prev hp q(YeK u parent prev Full)Fr Ptr Q)as[H|H].
+apply Heap;left;lia.
+apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _(Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold YB in Cell;lia.
Qed.

Theorem YiJa(x z y:T)child rec parent prev rest bs tx msg fence first:
YaK x child rec((parent,prev)::rest) ->
YrT x bs tx msg fence first ->
YH parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yct x parent prev ->pop_tail z y parent prev ->
YiHi x z child parent prev rest bs tx msg fence first ->
YiHi x y child parent prev rest bs tx msg fence first.
Proof.
intros C(owns&R&Seg)Fr Gap Low Room Before Effect Paths.
destruct R as(hp&_&_&_&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,Yev x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len(Seg child rec _ C p r(or_intror(or_intror Old))b len(or_introl Part)))as(_&_&Roof);lia. }
pose proof Effect as(_&_&_&Pass).
destruct Paths as[(Span&Move)|(u&v&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&First&Last&Move&End)].
- left;split;[exact(YiJZ x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more&Ru&Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru)Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move
(YeL v z y _ _ _ _ _ End(Pass bs tx msg fence first))))))))).
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Lim&_).
destruct(Yf8M u v h M H Al Lim Call)as(k&P&_&_&Hi).
destruct First as(D&G&W&_).
pose proof(Ynl x u parent prev Before D G W)as Full.
pose proof(YhMb u v parent prev h child M Fr Gap(proj1(proj1 I))Ch H Lim Al Full Call)as Returned.
exact(YiJZ x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End QcQs.

Module QcQt.
Import Q5n QSD Qkt Qhh QZ Qwx Qwu Qan QcQq QcQR Qfn QcQZ Qid Qaz QaA QcQC QHC QkN QuA QcQ4 Qy3 Qbz9 QbzA Qae QwB Qba Qqp.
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
Import Qyn QbrX Qb8f Qbwf Qdg Qar QY QhB Qj6 Qd1 QdC QgA Qfb Qcx Qix Qxw Qdh QiN Qc4 QaX Qbe Qap QfN QbY QaF QaU QkU QaY Qa4 QQ QbP Qcm Qab Qzg Qcg QJ Qac QlZ QcQj QcQ5 QcQl QcQX QcQi Q7h QcQs QcQ6 Qkm QN Qba QoN Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YiJb {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YH parent ->w2n child+280<=w2n parent ->
Ya3 y parent prev ->Yeb x y parent prev ->
Yct x parent prev ->
forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->
YQN x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first.

Theorem YiJc(start x y:T)j bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->
Ybt x log ->mapped x ->YbR start x ->Yuw start x ->
YrT x bs tx msg fence first ->Yr5 x msg ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->
w2n(YE bs)+59<=w2n tx ->Yaw x ->
YbM bs tx log bo arr floor ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
YbS(dec_clock x)y j ->
Ynr bs tx msg fence first x ->
YiJb x y bs pl rows n bo arr tx log buf msg fence first ->
YiIb start(clock y) ->YiIX start ->YiJV x ->YiJW start x y ->YiJU start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support
child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Yls _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:YlM y)by(destruct(YeQ y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg9p(dec_clock x)y j(proj1 M)Run Act Step)
as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcx.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\
(Yl y=Yl z \/exists h u,Yl h=Yl z/\evaluate(Yw5,h)=(None,u) /\Yl y=Yl u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ylv _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaM _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ylv _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJI start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YF in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Resources:Y5N en parent prev rest bs tx msg fence first).
{ refine(YiIF x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(RootEn:YiIE en bs tx msg fence first).
{ exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Ynl x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfG1 start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj2(proj1(YcNK x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yz)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:Yiq en parent).
{ unfold Yiq,Ybi in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:YFC en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhMS x en parent prev _(ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(Yh8K start x en child rec _ Bank Chain(YcD _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Mz:mapped z)by exact(YQ _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya3 u parent prev)by(change(Ya3(Yl u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhIS h u parent prev Mh Fr Room Su Catch))). }
assert(Parent:memory x rec=panSem.Word parent/\Yj x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail&E0);injection E0 as<- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent&Previous).
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
assert(Finish:Yaf(Some result))by(destruct Flow as[(rv& ->)|(exn& ->)];[exact Logic.I|reflexivity]).
assert(GetZ:YiIb start(clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0(N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en(Some result)z At Mid Sel Call Route Edge Visit End BodyRun Finish Time(proj1 Ce))as(HitEn&Fields&Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_& (hp&_&_&_&Ptr&_&Limit&_) &_).
pose proof(YiIs start x en child rec parent prev rest hp Bank Chain(Saved parent rec B Parent)Fr ltac:(lia)Ptr Limit High)as Parked.
pose proof(YiJC start x en child rec parent prev rest Bank Chain
(Saved parent rec B Parent)(YcD _ _ _ Ex)Fr High)as Output.
assert(EntryKey:Yi09 bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(YcD _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(YaM _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->Yj en rec i=Yj x rec i).
{ intros i Small;unfold Yj;apply(proj1 High);change(w2n Yz)with scratchStart.
destruct Fc as(_&Roof&_);rewrite Yq by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Yb9 x en bs tx msg fence first key Move Held))].
unfold Yj;rewrite(proj1 High);[exact Cell|change(w2n Yz)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
YQN en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi1h x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(Y9k mid ep(proj1 Mm)Call)as[Same|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
+rewrite(f_equal globals(eq_trans End(eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+destruct(YiJH e last W)as[->|(snap&cnt&_&Name0&Lt)].
*assert(Eq0:Yl en=Yl x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
*rewrite(f_equal globals(eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:YiJQ en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
destruct(YiJF en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)
Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn
(ChildEn Fc Child0) (fun u=>YiIw en u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first RtEn LinksEn Addr)
(YiIk x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets)High Transfer)
ltac:(intros post Pass L u Sw;
destruct(Pass(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RtEn)
as(more&Ru&Sub);
exact(YiIw post u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yej post bs tx msg fence first _ more Ru Sub)L Addr Sw))
Restore Output
(YiJR start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(Ymb YV(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)
Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths))as(v& (TargetV&Short) &Tail).
assert(Total:pop_tail v y parent prev).
{ refine(YiHw v z y parent prev Tail _).
refine(YiHv z y parent prev Fr ltac:(lia)Room _).
exact(YiHu z y parent prev Mz Fr ltac:(lia)Room St Exit). }
split.
{ rewrite<-TargetEn,<-TargetV;unfold Yj;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h&_&_&_&_&_&Lim&_&_&_&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
refine(YiJa x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia)Room Before
Total(YiHn x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End QcQt.

Module QcQu.
Import Qc0H.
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
Import QRN QkP Qc14 Qc15 QbVo Qbv6 Qb6 QbvY Qdg QY QgA Qh7 QaJ QaX Qb4 QfN QbY QaF QbEM Qkb Qs2 QQ QbP Qjo QsJ Qzg Qpu QWI Qkm QN Qaq Qba Qi8 Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YiJd {F}(s t:state 64 F)ev rec tail:=
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->
forall x,YB b len x ->memory t x=memory s x) /\
(exists l,YCn t ev rec l/\Yj t ev 88=panSem.Word l).

Lemma YiJe(s:S)frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r]rest IH];[exact(fun _=>Logic.I)|].
intros(_&O&Sep);exact(conj(IH O)Sep).
Qed.

Theorem YiJf(start x u:S)lower root stack ev rec tail pc bs tx msg fence first:
let a:=Ybm(Ya5(dec_clock x))pc in
let y:=YjJ(dec_clock x)u pc in
mapped x ->Y8 x ->evaluate(YA,a)=(None,u) ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yvh start x bs tx msg fence first ->
YeP a u bs tx msg fence first ->
(qbb a ev rec u \/YUk start a a u ev rec tail lower) ->
YbR start y ->Yt6 y ->
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~YF u ev ->~YHh u) ->
YiJd x y ev rec tail ->
Yuw start y.
Proof.
intros a y M(hp&fp&sp& (Hp&_) &_)Call C N((Bank&X) &Res)Pass Route Next Ord Hot Empty(Heap&Parent).
destruct(X ev rec tail C)as((l&Inv) &Park).
assert(Obs:Yeb x y ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
pose proof(Ypy x y ev rec _ _(proj2(proj2 C))
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(Move:YeP x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns(Ya1 x a bs tx msg fence first eq_refl owns R))as(more&T&Sub).
exists more;exact(conj(Ya1 u y bs tx msg fence first eq_refl more T)Sub). }
destruct(YhPm x y root stack ev rec tail l bs tx msg fence first hp
(proj1(evaluate_invariants _ _ _ _ Call)) (YhPl a u M Call)N Hp Inv
(Res ev rec tail C)Move Heap Park Obs Hot)as((Fp&Tl&Sep) &Away&Held).
pose proof(Yg0w _ _ Next)as B.
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&Capture&child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(lp&Place&Slot).
exact(proj1(YfYf start y ev rec tail lp bs tx msg fence first B
(conj Et(conj Ct Sp))Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~YF u ev).
{ unfold YF in Et|-*;intro E;rewrite Et in E;injection E as<-.
destruct(YaM _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Capture Diff fresh Ct)as(_&_&Ready).
destruct(YhOO y child fresh(YQ _ _ _ _ Call M)
(YhOP u y child fresh eq_refl(Ready child Et)))as(Full&lc&Place&Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaK y child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(YfAP y ev rec tail Fp Tl)as All.
refine(proj1(YfYf start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All
(YhGO y child fresh _(YiJe y _(Ord _ _ _ Ct0))Full All)Place Slot
(conj Parent(conj Sep Away)))).
destruct Held as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
+injection Pair as<- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+exact(Kept p r I b len Rel).
Qed.

Lemma YiJg(start a u:S)ev rec tail lower:
mapped u ->(qbb a ev rec u \/YUk start a a u ev rec tail lower) ->
~YF u ev ->~YHh u.
Proof.
intros M[(((Act&_) &_) &_)|(_&_&Capture&child&fresh&kind&msg&Act&Cur&_)]Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_&_&Ready).
destruct(Ready child Act)as(_&_&Seed).
exact(proj2(Seed u M eq_refl)).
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
Import Parameters.
Import Qbr9 QbvZ QY QT QU QeZ Qfb Qet QaJ QZ QbF Qap QfN QbY QaF Qf5 QQ Qbm QsJ QwG QaE Q5f QJ Qac QcQu QlZ Qa9S Qkm Qiu QN QGL Qat Qgy Qad Qae Qa6.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YZj {F}(a z:state 64 F)ev rec tail:=
YiJd a z ev rec tail/\
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory z p=memory a p).

Definition Y7s {F} op main(start a:state 64 F)ev rec tail:=
(forall h y r,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
YZj a y ev rec tail) /\
(forall h y exn,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh y/\YZj a y ev rec tail).

Theorem YiJh op main(start a out:S)ev rec tail hp:
Yt5 a ev rec tail ->Yo a hp ->scratchStart<=w2n rec ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev a p b len ->
w2n b+len<=scratchStart) ->
List.In op[240;241;242;244;245;250] ->
reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->
Y7s op main start a ev rec tail ->
evaluate(YA,a)=(None,out) ->YZj a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap(Success&Failed)Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMV op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNM op Valid))as Fn.
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Yzw main start en z op _ _ rv(Y8P op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x&y&val&Visit&Eq&Eval&Fin).
change(YZj a(Yl z)ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(Yzv main start en z op _ _ exn(Y8P op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YF(Yl z)ev/\
FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\
Ybh(Yl z) /\YZj a(Yl z)ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez&Cz&Bz& (Heap&l&Pl&Slot) &Keep).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnI entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(YZj a(Yl out)ev rec tail).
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
*change(YhGP u ev rec).
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Ydn in SameAddr;change(dimword 64)with 18446744073709551616 in*;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(YfAl a ev rec hp p(YeK a ev rec(proj1 Pack))Fe Hp Low Own).
Qed.

Lemma YiJi op main(start a u:S)ev rec tail l bs tx msg fence first:
YaK a ev rec tail ->xinv ev rec tail l a ->YrT a bs tx msg fence first ->
List.In op[240;241;242;244;245;250] ->
reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->
Y7s op main start a ev rec tail ->
evaluate(YA,a)=(None,u) ->YZj a u ev rec tail.
Proof.
intros C(Exec&Pack&_) (owns&R&Seg)Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp&_&_&_&H&_&Limit&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
refine(YiJh op main start a u ev rec tail hp Pack H(YcD a ev rec Exec)
_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n Yz)with scratchStart in Limit.
exact(N.le_trans _ _ _(proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D)))))Limit).
Qed.
End QcQv.

Module QcQw.
Import QcNu QcNq Qy3 QcLS QcNt Qbvp Qkd.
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

Import Qb8 QT Q8U Qb3 QaJ Qap QbU Qf5 QbM Qaj QcM6 QVe Qrk QpW QQ QjE Qab Qai Qao QJ Qbw Qac Qag QcQv Qk5 Qaa QaI QN QG Qd8 QEw QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition YiJj {F} op(a:state 64 F)ev rec tail:=
forall h y result,reached YA a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->
YZj a y ev rec tail.

Lemma YiJk tail input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
((forall e pre,reached YA a(Yh(Yaz op))e ->Yl e=Yl a ->
evaluate(YdK(Yh(Yaz op)),e)=(None,pre) ->Yiq pre ev) ->
(forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall site name args,Ydr YhW name=true ->name<>strlit "extend_memory" ->YN site name args ->
YcE(YdK(Yh(Yaz op)))h(rjbL h ev rec)site name args) ->
YiJj op a ev rec tail) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6S input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBT input ctxt s0 k lower a u e e ev rec Yg6(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(Ya0 a(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yh5 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(Ya0 a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7j input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiBm input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiBo _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6T a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:YiJj op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At(Yn _ _ _ _ _ _ Site At)Eq). }
intros e pre Rl Feq Pre.
set(f0:=Yaz op)in*.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Feq);
split;[exact(conj(Yer a e ev rec MG Ex)(fun q _=>eq_refl))|];
split;[exact(Yen a e ev MG Pb)|];
unfold Y8,YaL in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(YiBh e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter InnerBody Fl.
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YFm start x z e site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(YhGw start x z site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
assert(MG:Yy h=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(Yfyz start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)
Fr Gap(WWcb h _ Kind At Root Eq)(Yer a h ev rec MG Ex)
(Yen a h ev MG Pb)Ah Run)as((((V&C&E&_) &_) &_) &_).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcQw.

Module QcQx.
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

Import QCx Qbvl QbY1 QT Qd3 Qet QaJ Qap Qf5 QgF Qbq QbT QbP Qbm Qai QJ Qac QcQw Qk5 Qy3 Qkm Qaa QN Qaq QG Qav.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.

Definition YNM {F}(s pre:state 64 F)ev:=
forall rec a,YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
YeC ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).

 
Lemma YiJl(s pre:S)ev:
YNM s pre ev ->
YCL s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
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

Definition YiJm {F} op(a:state 64 F)ev(rec:word 64)tail:=
let body:=Yh(Yaz op)in
(forall h,reached YA a body h ->Yl h=Yl a ->
forall pre rr,evaluate(YdK body,h)=(rr,pre) ->YaW rr ->
YNM a pre ev) /\
(forall h y r,reached YA a body h ->Yl h=Yl a ->
evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yev a p b len ->
forall x,YB b len x ->memory y x=memory a x).

Lemma YiJn input ctxt s0 k lower(a u:S)op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Y8 a ->
(forall e pre,reached YA a(Yh(Yaz op))e ->Yl e=Yl a ->
evaluate(YdK(Yh(Yaz op)),e)=(None,pre) ->Yiq pre ev) ->
YiJm op a ev rec tail ->
YiJj op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room(Prefix&Heap)h y r At Eq Eval Flow.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(YhGo input ctxt s0 k lower a h y(Yaz op)r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(Yn _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le)Kind Nest X Hp Hi
(fun pre rr E L=>YiJl a pre ev(Prefix h At Eq pre rr E L))
(fun pre E=>Room h pre At Eq E)Eval Flow)
as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QcQx.

Module QcQy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbvj QKx QbXy Qbvk Qet QbP Qbm QcQv QcQx QeN QN Qav.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiJo(s t:S)ev rec root stack tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y8 s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YNM s t ev ->YkX s t bs tx msg fence first(fun _ _=>True) ->
YZj s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
pose proof(YiJl s t ev Cells)as Pre.
destruct(YhGj s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre(YX9 t ev))as(Keep&_).
pose proof(YhGm s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre(YX9 t ev))as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End QcQy.

Module QcQz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QRD QKx Qb6 QrX Qan Qme Qd5 QaI QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YiJp sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n YG<=w2n bs ->
fresh_output x z hp stop ->
Yam x bs pl rows n bo arr tx log builder msg fence first ->
YkX x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc0 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
pose proof(YZl x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yc0 x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YB in Cell;lia.
Qed.
End QcQz.

Module QcR0.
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
Import QkP QbcV QCx QRD QbcC QKx QbcB Qbc7 QH6 QcM0 QrX Qan Qap QbM QgL Qcb QakJ Qme Qd5 QQ Qab QcQz QN Qad Qav Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiJq sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n YG<=w2n bs ->
fresh_output x z hp stop ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
YdR z bs pl rows n bo arr tx log builder msg fence first/\
YkX x z bs tx msg fence first sel.
Proof.
intros Floor Out(RM&Cache&Idx).
split;[|exact(YiJp sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc0 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(YqN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(YdgH x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
Qed.

Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiJr builder(x:S):=
(((Ykx e x ev ev ev ev ev ev rec watch/\
(YdR x bs pl rows n bo arr tx log builder msg fence first/\
YkX e x bs tx msg fence first sel)) /\
Yad x ev/\Y8 x) /\record_words e x rec).

Lemma YiJs builder second early:
w2n rec<=w2n watch ->mapped e ->Yb4 e Yc8 Yc7 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_cut early second)e(YiJr builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as((((_&Cell) &Ix&Pack) &Buf&Ga) &Words).
destruct(Ygan x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
destruct(YiJq sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz&Step).
assert(Empty:QkP.YeP e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(Yib e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc e en second _ M Layout(Ygbd early second e en f args Visit))as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbp x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End QcR0.

Module QcR1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx QbXo Qo2 QY QT Qkd Qd3 Qh2 QZ Qap QbU QbM Qx6 QaU QgF Qbq QQ QjE Qi7 Qab Qao QJ Qbw Qac Qag QcQx Qk5 QN QG Qd8 Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y8f(o:S)ev rec q(x:S):=
cellP x ev rec q(memory o q) /\Yad x ev/\Y8 x.

Lemma YiJt(start x z o:S)site ev rec args p ls rt r q:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->Y8f o ev rec q x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Y8f o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap(_&_&Rx&N32&N40)((Sx&Bank&Cell) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.

Lemma YiJu(start o e pre:S)f ev r:
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(Yh f)e ->Yl e=Yl o ->
Yad o ev ->Y8 o ->
(forall rec q,YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->
YeC ev rec q ->cellP o ev rec q(memory o q) ->
forall site name args,Ydr YhW name=true ->name<>strlit "extend_memory" ->YN site name args ->
YcE(YdK(Yh f))e(Y8f o ev rec q)site name args) ->
evaluate(YdK(Yh f),e)=(r,pre) ->YaW r ->YNM o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:Yy e=Yy o)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ae:Y8 e).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,QkP.YeP o y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgSP o ev ev ev ev ev ev rec q Fr Gap Clear Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Cell) &_) &B&A)Enter Eval Good.
assert(Keep:Y8f o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI Yg6 _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
exact(YiJt start x z o site' ev rec args p ls rt out q(proj1 M)Root H
(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At
(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I)
(conj(Yen o e ev MG Buf)Ae)).
Qed.
End QcR1.

Module QcR2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx Qc1E QKx QH6 Qo2 QY QcLt Qh2 QZ Qap Qx6 QaU QpW QQ Qi7 Q5v Qao QJ QcR0 QcR1 QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiJv(start x z:S)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap((Sx&_) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
intros i Le;unfold Yj;apply Hz;
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;
try(intro Alias;apply(f_equal(@w2n 64))in Alias);
first[rewrite !Yq in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.

Lemma YiJw sel(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->
YiJr e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YiJr e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear((((_&Cell) &Ix&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiJt start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiJv start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(Yi5a start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D&B&Keys&Writes) &_).
assert(Empty:YeP e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Ix)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))).
- exact(Yib e x z _ _ _ _ _ sel Pack(YhQ2 sel start x z ev rec site args p ls rt r bs tx msg fence first
Cs Root Here Mx Fr Gap(proj1 Cell)Buf Ga Enter Body Fl)).
Qed.
End QcR2.

Module QcR3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QJj QKx Qef QY QT QcLu QcLx QcLz QcM3 Qnk Qan QaJ QZ Qap QgL QXU QpW Qsz QQ Qa8 Qab QVg Qai Qao QJ Qbw QcR0 QcPN Qaa QN QkE QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiJx sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yh guestFn_op_create)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->YN site(strlit "get_account")args ->
YcE(creation_prefix false)e(YiJr e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Index&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi3h input ctxt s0 k lower a u e x ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5g start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi66 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yim x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yi61 input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YIF input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:YeP e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(Yib e x z _ _ _ _ _ sel Pack _).
refine(Yib x c z _ _ _ _ _ sel(Yof x c _ _ _ _ _ sel eq_refl)_).
exact(YiFg sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(Ywd bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QcR3.
