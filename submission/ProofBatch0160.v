From Candidate Require Import ProofBatch0000 ProofBatch0008 ProofBatch0009 ProofBatch0018 ProofBatch0040 ProofBatch0007 ProofBatch0003 ProofBatch0017 ProofBatch0014 ProofBatch0001 ProofBatch0005 ProofBatch0016 ProofBatch0019 ProofBatch0041 ProofBatch0035 ProofBatch0039 ProofBatch0021 ProofBatch0020 ProofBatch0042 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0015 ProofBatch0013 ProofBatch0022 ProofBatch0119 ProofBatch0154 ProofBatch0155 ProofBatch0065 ProofBatch0152 ProofBatch0149 ProofBatch0156 ProofBatch0159 ProofBatch0025 ProofBatch0076 ProofBatch0130 ProofBatch0129 ProofBatch0126 ProofBatch0124 ProofBatch0120 ProofBatch0091 ProofBatch0036 ProofBatch0059 ProofBatch0012 ProofBatch0030 ProofBatch0063 ProofBatch0057 ProofBatch0054 ProofBatch0090 ProofBatch0127 ProofBatch0097 ProofBatch0080 ProofBatch0100 ProofBatch0077 ProofBatch0004 ProofBatch0066 ProofBatch0023 ProofBatch0047 ProofBatch0081 ProofBatch0146 ProofBatch0145 ProofBatch0128 ProofBatch0123 ProofBatch0075 ProofBatch0037 ProofBatch0087 ProofBatch0131 ProofBatch0138 ProofBatch0144 ProofBatch0058 ProofBatch0024 ProofBatch0107 ProofBatch0092 ProofBatch0006 ProofBatch0055 ProofBatch0067 ProofBatch0098 ProofBatch0083 ProofBatch0084 ProofBatch0082 ProofBatch0086 ProofBatch0085 ProofBatch0095 ProofBatch0089 ProofBatch0073 ProofBatch0043 ProofBatch0056 ProofBatch0094 ProofBatch0113 ProofBatch0122 ProofBatch0121 ProofBatch0099 ProofBatch0062 ProofBatch0046 ProofBatch0110 ProofBatch0079 ProofBatch0011 ProofBatch0147 ProofBatch0141 ProofBatch0053 ProofBatch0116 ProofBatch0044 ProofBatch0125 ProofBatch0088 ProofBatch0117 ProofBatch0132 ProofBatch0061 ProofBatch0135 ProofBatch0148 ProofBatch0142 ProofBatch0150 ProofBatch0028 ProofBatch0078 ProofBatch0064 ProofBatch0072 ProofBatch0074 ProofBatch0010 ProofBatch0033 ProofBatch0071 ProofBatch0038 ProofBatch0052 ProofBatch0034 ProofBatch0068 ProofBatch0049 ProofBatch0031 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0029 ProofBatch0050 ProofBatch0032 ProofBatch0060 ProofBatch0106 ProofBatch0101 ProofBatch0118 ProofBatch0096 ProofBatch0102 ProofBatch0158 ProofBatch0151 ProofBatch0136 ProofBatch0157 ProofBatch0109 ProofBatch0103 ProofBatch0093 ProofBatch0105 ProofBatch0134 ProofBatch0114 ProofBatch0133 ProofBatch0137 ProofBatch0104 ProofBatch0112 ProofBatch0139 ProofBatch0140 ProofBatch0111.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Stdlib Require Lia List ZArith Relations.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common wordLang.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.

Module QaaI.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QbQQ QbkF QaYj Qtx QazU QamD Qawg.

 
Definition lean_rate:N:=3000000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YHg root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YPt root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yeg Yi8)sharp_rows.
Definition curves:rows_fun:=known YOR YRJ.
Definition digits:rows_fun:=least base_rows(known(fst Qbkx.sharp_state) (snd Qbkx.sharp_state)).
Local Abbreviation grown T p:=(grow lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n) ->Yfc lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yfc lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YeT:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yg1(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_sha:Yg1(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_ripemd:Yg1(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_p256:Yg1(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g1:Yg1(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g2:Yg1(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_pairs:Yg1(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_modexp:Yg1(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_cast_no_check(eq_refl true). Qed.
 
Definition pre_new:N:=735866798490318.


Lemma new_computed:Yg1(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_cast_no_check(eq_refl true). Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Lemma base_hold:holds root start base_rows.
Proof. exact(YmZ root start Yi8 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YOR YRJ Y7l Y95)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Qbkx.sharp_state).
{ unfold Qbkx.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@QaVP.Yar6 F)|constructor;[exact(Qbkx.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Yfc lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YhP _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YhP _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YhP _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YhP _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YhP _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YhP _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YhP _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YhP _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yfc lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ych lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start Yqe s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ych lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YhP _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YMS lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QaaI.

Module Qb0G.
Import QgD Qap.
Import Qaj3 QbxB QaFK Q6i Qacw QaGD Qje Qi0 QauK Qlc QnF Qbj Qa5 Qya QiS QiR Qa3 Qjq QU QcW QaL Qvk Qcf Qas QdA.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QbQj QbEr Qbof Qcc Qbh Qf7 QaGD.
Import Qbog QaZj Qa0t Qec QtY QaIw Q7G Qbj Qa5 Qjy QbG Qa1 QAB Qbqe Qai QdA QbE Qp8 QbH QG Qcx QagA QafG QX1 Qu5.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=
exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,
Yaut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head /\
YjL head(cut+1)(YacF bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Import QaZ QaV.
Definition Yabh(start:T)lower:=forall head x,
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->lower+1<=clock x ->YbL start x ->
Yaco x /\
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->Ya3P en parent prev).

Definition Ykga(x:T)lower:=(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->Ya3P en parent prev).

Theorem YkfI input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->
forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->
Yal Yap x=true ->cut+1<=clock x ->Yaco x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut) ->
Ykga x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(Yd3 _ _ _ _ _ Route)as Path.
pose proof(Y4b _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)
as(bo & arr & pl & rows & n & bs & ws & msg & tx & log & buf & dir & floor & fence & first & packet & stop & owns & Pack & Fuel).
destruct(YcH _ _ _ U0 P0)as(U & P).
destruct(Ya1O bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)
D U P Seeds Pack Fuel)as(Keep & Heads & _).
destruct(Keep x Pre On Tick)as(Hist & Live).
destruct(Heads x Hist On Tick)as(Active & Storage).
pose proof Pack as((Site & Origin & M) & (_ & Nib & Sponge & Low & Floor & PL & Bound & Geo & Room) & _ & Cover & _).
assert(HeapWords:forall enS,reached driver head Qcz.finish_body enS ->Ybt enS log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx & Lx).
refine(history_publication_heap input ctxt s0 k cut Qcz.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcz.finish_body enS ->Ybt enS log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
YpY).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx & Lx).
refine(YV2 input ctxt s0 k cut Qcz.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcz.finish_body enS ->Ybt enS log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygo start Qcz.finish_body enS).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YGG input ctxt s0 k cut Qcz.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Ycf head x Pre)as Loop.
destruct(YeF x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YbcD _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a & f & _ & Same & Epi & Test & End).
assert(Eq:Yl en=Yl f)by(transitivity(Yl(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(YeyH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest
Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq
(Yn _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.

Theorem Ykgg input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->
(forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->
Yal Yap x=true ->cut+1<=clock x ->YbL start x ->
Yaco x /\(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut)) ->
Yabh start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved & Data).
split;[exact Saved|].
exact(YkfI input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.

Import QgD Qap.
Import Qaj3 QbxB QaFK Q6i Qacw QaGD Qje Qi0 QauK Qlc QnF Qbj Qa5 Qya QiS QiR Qa3 Qjq QU QcW QaL Qvk Qcf Qas QdA.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QbQj QbEr Qbof Qcc Qbh Qf7 QaGD.
Import Qbog QaZj Qa0t Qec QtY QaIw Q7G Qbj Qa5 Qjy QbG Qa1 QAB Qbqe Qai QdA QbE Qp8 QbH QG Qcx QagA QafG QX1 Qu5.

Import QbIa Qps Qqb Qnb QEo QCN QnE QBg QzK QmW QcY Qlo QaN.

Import QbLx Qave QbgB Qhq.

Import QaIy.
Theorem Ykgk input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YcLq start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.

apply(Ykgg input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply YcLp;exact(Saved head x At Pre On Time Bank)|].
exact(YcYH input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End Qb0G.

Module QdST.
Import Qb0G.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import Qa4P.
Open Scope N_scope.
Theorem Ykgh input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YcAg start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(Ykgk input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YdUN input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Ydob input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open & Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start)
(Yn _ _ _ _ _ _ At(Ycf head x Pre)))as Mx.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc & u & b & n & Pc & Byte & Call & _ & End & _)].
- exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia QZ Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN QY Qcc Qgw Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import QaR5 QSU Q6b BBCopy QmK QwI.
Import QaE.
Import Qboh.
Open Scope N_scope.
Theorem YkfP input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUO start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykgh input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YdUX input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(Yn _ _ _ _ _ _ H(Qc6.Ycf head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YeF x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(classic(YbM(dec_clock x)y j))as[Step|Go].
{ exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaH _ _ _ _(Qc6.Ycf head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(YbhL input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev & rec & tail & root & stack & Ex & Nest & Ch & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(YadP b))as[Plain|Other].
- destruct(YdUM input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(YaaT input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base & n & (G0 & ev0 & rec0 & E & _ & Al & _) & Cap).
assert(Pay:Y6c x).
{ split;[exists n;split;[exact G0|unfold Ybzh;lia]|].
intros child A;unfold YD in A,E;rewrite E in A;injection A as <-;exact Al. }
destruct(YHh _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(Ycvv x site Pay eq_refl Ready)as(Copy & Store & _).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64
(Yy5 start site cut M(Yad _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & _ & _ & Journal).
destruct(Journal Pre Here site eq_refl)as((hp & old & fresh & warm & _ & _ & Max & B & T & F & Msg & EndHeap & Ptr & _) & _).
change(w2n Yy)with scratchStart in Max.
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(YdUB input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qgw Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QZ QaE QaR5 QSU Q6b BBCopy QmK QwI QY QbQ QaWV QPf Qatb Q6W.
Import QaUR.
Open Scope N_scope.
Theorem YkfO input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUI start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfP input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(YdUZ site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Ch & _ & _ & Buf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(YdUH input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qgw Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QZ QaE QaR5 QSU Q6b BBCopy QmK QwI QY QbQ QaWV QPf Qatb Q6W.
Import QaUR Qatc Qba0 QeJ Qxg QcK QdL Q1w Qga Qbv.
Import Qb50.
Open Scope N_scope.
Theorem YkfN input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
saved_log_left start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfO input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & ((_ & Full) & _) & _).
destruct(Full ev rec tail C)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yab site ev)by exact Bf.
destruct(Yub site ev Buf Arena(Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(Ybo site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydp site ev)as Al.
destruct(YarU start site u root stack ev rec tail l(w2n b)_ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank & _).
apply(YEe x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YcrK start site u root stack ev rec tail l(w2n b)_ _ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(Yzf ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import Qiy QbF Qb1 Qm3 QjF Qca Qa1 QaqF Qa3z Qa2i QbK Qia Qa7 QaQ QbE QdA QaBK Qaa Qc6 Qbj Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY Qas Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QaE QaR5 QSU Q6b BBCopy QmK QwI QaWV QPf Qatb Q6W.
Import QaUR Qatc Qba0 Qxg QcK QdL Q1w Qga Qbv.
Import Qb50 QdI.
Import QTS Qd6 Qbe Qa1V Qxu QaVh Qaqw QaGx QaWQ QY QT QU QeO Qel QZ QFC QaV Qnf Qazr Qa6 QEi QaH Qac QVO Qis QiU QEZ Qa3 Qay Qk5 Qaz Qby QhH.
Import QUk Qb4x.
Import Qkh Qart QbjZ QbYP QlJ Qgw Qfq Qb8 QeJ QFB Qy3 QEK QaK Qap QbQ Qaj QuH QGB QaD QhE QQ QbS Qbp QqM Qab QJ QfY Qag QW4 Qb4Q QeX QjA QaG QN Qaq QG Qae.
Import QbsE.
Open Scope N_scope.
Theorem YkfU input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUV start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfN input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & _ & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(Rt & _ & Before & After & _ & _ & _ & J & Cap).
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YdUW input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first
D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qgw Qjp QaGm Qor.
Import QaRo Qcy QaN QAl QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QZ QaE QaR5 QSU Q6b BBCopy QmK QwI QY QbQ QaWV QPf Qatb Q6W.
Import QaUR Qatc Qba0 QeJ Qxg QcK QdL Q1w Qga Qbv.
Import QbsE Qcyb Qcyc QacP QvG QeD QCN Qdi.
Import QbLy.
Open Scope N_scope.
Theorem YkfQ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
saved_self_left start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfU input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H(Qc6.Ycf head x Pre)))as Mx.
destruct(YaQ YI YU(dec_clock x))as(j & Work).
destruct(YdUs(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaH _ _ _ _(Qc6.Ycf head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YdIC input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open
(YaaT input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)
as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & Ix & Target).
pose proof(Yfh x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfS bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YbkK input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words & _).
apply(YEe x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(YdUP input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(Yzf ev rec i Fe Gap Choice))
(YIO site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN QJ QG QaK Qai Qan Qa6 QbS Qp1 Qgf QdN QaBZ Qel QLW QhE QQ Qaj Qab QEZ QW4 QjY QaW Qaa Qag QaVi QbOM QVG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaBK Qec Qps Qqb Qnb Qhq QbLy Qcc Qmz QeJ QuH QeX Qb9 QjA QbQ QlB QbT7 QZ QanK Qfq.
Import Qb51.
Open Scope N_scope.
Theorem YkfL input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUo start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfQ input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycn site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yef(Yl x)p ptr len);rewrite <-Eq;exact Item. }
assert(Ba:Yab site ev)by(change(Yab(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yiw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(Yc0L input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post & Obs & _).
apply(YEe x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yzf ev rec i Fe Gap Choice)as(Unt & Hand).
exact(YdUp input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr
D Acc Site U P ltac:(lia)Floor Order Nest(Ycz site ev rec Ex)
(conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear)
(YIO site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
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
Import QN QJ QG QaK Qai Qan Qa6 QbS Qp1 Qgf QdN QaBZ Qel QLW QhE QQ Qaj Qab QEZ QW4 QjY QaW Qaa Qag QaVi QbOM QVG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaBK Qec Qps Qqb Qnb Qhq QbLy Qcc Qmz QeJ QuH QeX Qb9 QjA QbQ QlB QbT7 QZ QanK Qfq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QjY Qa4j Qa5u Qart QL4 Qgw Qfq QeJ Qan QaK QZ Qf7 QaE QbQ Qaj QhE Qp1 QMB QbHp QbHq QdN QQ Qa6 QbS Qbp Qgf QqM Qab Qai QJ Qac Qag Qb4R Qbr6 QbPK QeX QN QEZ QG Qet.
Import Qb51 QclQ Qcyd Qa4o.
Import Qboi.
Open Scope N_scope.
Theorem YkfM input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUw start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfL input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycn site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yef(Yl x)p ptr len);rewrite <-Eq;exact Item. }
assert(Ba:Yab site ev)by(change(Yab(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yiw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yc0O input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post & Obs & _).
apply(YEe x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yzf ev rec i Fe Gap Choice)as(Unt & Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_ & Top & _).
rewrite Yq in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YdUx input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr
(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand
(YIO site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN Qbp Qah QaK Qba QjA QK8 QJ QT Qac Qa3 Qao Qj9 Qbiv QG Qb8 Qap QdN Qai QvU QbQ BBCopy Qaw Qjf QY QQ Qaj QlJ QuH Qab QaJl Qby Qaz QGB Qc8 QaNz QaBZ QZ QanK Qfq QW4 Qag Qsb Qaa Qga QEj QblK QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak QaqF QaRo QaE QmK QaUR QaBK Qec Qps Qqb Qnb Qhq Qboi QbS Qcc Qmz QeJ Qi0 QaAs QRi.
Import QbsF.
Open Scope N_scope.
Theorem YkfS input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUE start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfM input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & Storage).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(YaDx input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site(proj2 L) (proj1 StorageSite))as(Head & _).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qba QjA QK8 Qa3 Qao Qj9 Qbiv QG Qb8 QdN Qai QvU QbQ BBCopy Qaj QlJ QuH Qab QaJl Qby Qaz QGB Qc8 QaNz QaBZ QanK QW4 Qag Qsb Qaa Qga QEj QblK QaQ QbE Qa5 QaIy Qlo QAl QaqF QaRo QmK QaUR QaBK Qec Qps Qqb Qnb Qhq Qboi Qmz QeJ Qi0 QaAs QRi.
Import QbsF QZP Qgd QiT Qho Qy9 QaGm Qsg QaXj.
Import Qma QLW Qpx Qb9 Qave Qa5w Qel Qgw Qia Qjf Qfq Qf7 Qcc QaE QaL QbS QcO Qcf Qni QmP Q8x Qkf Qjp QnQ.
Import Qdi QJ Qbj Qaw QbwK Qazo QdA QaWV QPf Qor.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QbEs.
Open Scope N_scope.
Theorem YkfR input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUG start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(YkfS input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaQ YI YU(dec_clock x))as(j & Work).
destruct(classic(YbM(dec_clock x)y j))as[Step|Go].
{ exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YdE2(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Yer site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No
(YAn(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(YwX _ W)as(J & Ji & _).
exfalso;exact(Ybik b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev & rec & tail & root & stack & Live0 & Nest & Spill & _).
pose proof(proj1 Live0)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:Ydo site u ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(YaqZ site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YD site ev)in Ev;unfold YD in Active,Ev;rewrite Ev in Active;injection Active as <-.
exact(YatK site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YEe x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(Yzf ev rec i Fr Gap I)as(A & C).
exact(proj2(YaKY site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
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
Import Qah Qba QjA QK8 Qa3 Qao Qj9 Qbiv QG Qb8 QdN Qai QvU QbQ BBCopy Qaj QlJ QuH Qab QaJl Qby Qaz QGB Qc8 QaNz QaBZ QanK QW4 Qag Qsb Qaa Qga QEj QblK QaQ QbE Qa5 QaIy Qlo QAl QaqF QaRo QmK QaUR QaBK Qec Qps Qqb Qnb Qhq Qboi Qmz QeJ Qi0 QaAs QRi.
Import QbsF QZP Qgd QiT Qho Qy9 QaGm Qsg QaXj.
Import Qma QLW Qpx Qb9 Qave Qa5w Qel Qgw Qia Qjf Qfq Qf7 Qcc QaE QaL QbS QcO Qcf Qni QmP Q8x Qkf Qjp QnQ.
Import Qdi QJ Qbj Qaw QbwK Qazo QdA QaWV QPf Qor.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QbEs QbQl Qu4 Qsq QbsE.
Import Qk4 Qcye.
Import QbUN.
Open Scope N_scope.
Theorem YkfT input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
dispatch_ready 85(Ywo cut)start cut ->YdUR start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(YkfR input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(YwX _ W)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & Storage).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YdUQ input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak
D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem Ykgi input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
dispatch_ready 85(Ywo cut)start cut ->dispatch_ready 255 Yvt start cut ->YdUD start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(YkfT input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yao1 in W;cbn[List.In]in W|-*;intuition lia. }
destruct(YwX _ W)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YdUu input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia)
(Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qba QK8 Qa3 Qao Qj9 Qbiv Qb8 QdN QvU QbQ BBCopy QlJ QuH QaJl Qby Qaz QGB Qc8 QaNz QaBZ QanK QW4 Qag Qsb Qga QEj QblK QAl QaqF QaRo QmK QaUR Qboi Qmz QeJ Qi0 QaAs QRi.
Import QbsF QZP Qgd QiT Qho Qy9 Qsg QaXj.
Import Qma QLW Qpx Qb9 Qave Qa5w Qel Qgw Qia Qjf Qfq Qf7 Qcc QaE QbS QcO Qcf Qni QmP Q8x Qkf Qjp QnQ.
Import Qdi Qaw QbwK Qazo QaWV QPf Qor.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC Qdr QaF QaJ Qbd.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import Qyf QcE.
Import Qdu QbN.
Import QAI QaY.
Import Qok.
Import QbEs QbQl Qu4 Qsq QbsE.
Import QbUN Qa3k Qur QuX QbgB QbUL Qbh QaL QIK QcW QkL QjA Qk4 QaR.
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia QZ Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qap Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN QY Qcc Qgw Qjp QaGm Qdi Qor.
Import QaT5.
Open Scope N_scope.
Theorem Ykgj input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
dispatch_ready 85(Ywo cut)start cut ->dispatch_ready 255 Yvt start cut ->YXS start cut ->YatA start cut ->Yabh start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(Ykgi input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & _).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first
(fun z=>exists owns,YZ z bs tx msg fence first owns /\YiM head msg owns)
H(fun _ A=>A))as(_ & _ & _ & Route & _).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yc2Y start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result
(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdST.

Module QbQR.

Import QbUP.
Import QYo.
Import Qqu Q0Y Qbqf Qps.
Import Qb52.
Import Qbg2 QaGC Qa8U.
Import QaXb.
Import QbIc Q0j QbZ6 QmW Qbkm QbZ5 Q8Q.

Import QbUR.
Import QbZ7 Qb54.
Import QaT6 Q8W QX6.
Import QXT QAr Q1B.
Import Qur Qgd QuD QPM.
Import QTe QFR.
Import QbZ9 Qkm.
Import QbQn QbUM QEo QbHs Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgj Qmp Qfm Qhq Qku Qb2 QvS QwD Qkq QMw QuC QvU Qjw QaN Qc6 QCK QZr QeP Qk4 QcB QLf Q8j Q6I QbUQ Qbg3 Qmm QX6 Q7f QaB5 Qps Qk1 QaNG QapO QPF QbQm QPn Q2E QaBr QbId QPZ Qajy QkF Qai Qkx Qe6 Qfg Qeo QjQ QJ Qec Qxd Qi1 Qcx QcY Qaa QN QYT Qxj Q3w QFr Qk8 Qx5 QG Qlo Qsq QwP QUZ QnM Qu4 Qju QkB Q7Y QbQn Qms QFJ Qlz.
Import Qq5 QpU Qga Qlg Qph QvW QhR Qcy.
Import Q0J.
Import Qqb QNB.
Import Qb55 Qcdv Qcm3.
Import Qbu2 Qcm4 Qcm7 Qcm8 Qcm9 Qcna QbdU Qcnb Qcdw.
Import QvQ QuD QaT5.
Import Qwr Qb0G QdST.
Open Scope N_scope.
Lemma YkfX input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
Ymz start(lower+1) ->YTL start lower ->
Yp0 start(lower+1) ->YAs start(lower+1) ->
YzN start(lower+1) ->Ybhg start(lower+1) ->lower+1<=clock start ->Yabh start(lower+1).
Proof.
intros D start U P Hist(Warm & Roll & _)Light Paid Cr Memory.
intro In.
destruct(YcH _ _ _ U P)as(Up & Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_ & _ & Meter) & Sites) & _ & NextRoll & _).
destruct(Sites In)as((Seeds & _) & _ & _ & Heads & _).
pose proof Light as(_ & _ & Destroy & _ & _ & Writes & Core).
pose proof(YbvW input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(Ybig input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(Ykgj input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy
(YcVQ input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch)
(YcwF input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.

Lemma YjHu input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
meter_steps start ->Ypg start ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->lower+1<=clock start ->Yabh start(lower+1).
Proof.
intros D start Steps(T & Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core & Se & _) & Sender & Create & Self & Transient & Storage & _ & Logs & Destruct & Writes).
pose proof(Yagk start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(YcH _ _ _ U P)as(Up & Pp).
assert(Paid:YAs start(lower+1)).
{ exact(Ycaz input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(YkfX input ctxt s0 k lower D U P HistL(proj2(Full lower U P))
(conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.



Import QYo.
Import Q0Y.
Import Q0j.

Import Qps Qkm Qms.
Import QTe QFR QXT QAr Q1B.
Import Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS QwD Qkq QeP Qk1 QkF Qai Qkx Qe6 Qfg Qeo QjQ QJ Qec Qxd Qi1 QcY QFr Qx5 QwP Qu4 Qju QkB QNB.
Import Qk4 QFJ QCK Qxj Qsq QvU QuC Qmp.
Import Q0J.
Import QaN Qqb Qwr QMR Qms Qaa QN.
Import Q3p Q3y Q3G Q3E.
Import Qbok Qbqi QaYg Qbkq Qbqj QbiO.
Import QzK QmW Qbg5 Qbkr Qbfa Qbfc QaqF Qavo QaM8 Qa1t Qawf QbcD QPn QalY Qa5 Qa1 Qbj QaQ QbE.
Import Qbmj.
Import Qbag.
Import QbdU Qgd Qk8.
Import QCB.
Import Qb6p.
Import QcnC.
Import Qgi Qgl.
Import QkJ QhM QKE.
Import Qau Qcx QdC QcB.
Theorem Yekp:covered_starts(fun _ _ s0 k=>1<=k -> Yabh(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YdXC input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)
as(Sites & Steps & Later & Arrays & Merge).
assert(Metered:Qwr.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core & Sender & Create & Self & Transient & Storage & Paid & Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(YcH _ _ _ U P)as(U1 & P1).
apply(Ybc8 input ctxt s0 k(lower+1+1)D U1 P1).
refine(Yb3Q input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_ & _ & _ & _ & _ & _ & Pay & _).
exact Pay.
}
pose proof(YbXK input ctxt s0 k D Metered)as History.

destruct(Ydh input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M & Sites0 & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites0))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
exact(YjHu input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QbQR.

Module QcQc.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch QaU Qgn QoZ QG QU QbD Qac QbA.
Open Scope N_scope.

Import Qak Qm5 Qce Qah QaE.
Local Abbreviation root := Yc0.
Local Abbreviation union := (Yh guestFn_htab_union_into).
Import Q82.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent :
code start=Yi -> YD start parent ->
reached root start union en -> exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl & Parents & Closed & Sites & Check & Fn).
destruct(Ygb union_header(fun _=>false)named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)
as(site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YcEG site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(YaT _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc9 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ya7(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(Ykx 136))as[src|]eqn:S;[|discriminate].
injection Args as <-.
unfold Ya7 in T;cbn[eval]in T;rewrite(Ydy caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as <-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists(Y8(memory caller)parent 136);reflexivity.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s Qaf.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy Qek QaQ QaK Qa1 Qac.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qaa Qab QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qaew.
Import QadF QBT QwM.
Import QacM QFK Qqk.
Import QbL Qabj Qm5 QxN QP2.
Import Qae6 QmL.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl.
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import QaeP Qld Q1S Qcz.
Import QaoF QKb QTi Q9C QCq Qyr Qbb8 Q3t Q82 QDE Qaij Q6q QBc QaaT Qacr QabP Qae5 QDF Qaex QaeN Qaev QaeO Qabk Qaey Qya QqM QNG QO0 Qjz QKd QaqF Qcdp.
Import Qxo.
Import QbIb.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:
mapped u ->YG parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YD u parent ->Ya u(strlit "child")child ->
YAO u parent prev ->forall en,reached root u union en ->
exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst /\ Ymt en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab & keys & nodes & ord & cap & size & stride & Htab & R & Order & Own & Rb & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp & Ptr & Limit).
rewrite <-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst & D).
destruct(Yajn u en parent dst(proj1 Mu)Act At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(Yas1 u parent child Mu Act Ch Above Fr)
Own keys nodes ord cap size stride R Order caller Call)as(Field & Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite <-Etab;unfold Y8;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(YaxH u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop & Ptr' & Lo & Hi).
assert(Re:Ymt en tab keys nodes ord cap size stride).
{ refine(YSZ u en tab keys nodes ord cap size stride R(YbN _ _ _ _ At)_ _).
- intros low(h & H & B & _);unfold Yo in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;exact(conj D Re).
Qed.
End QcQc.

Module QbVp.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaGK Qa3y QaVd Q82 Qkr Qch Qax Qcr QaU Qjb QaP QaJ Q9B Qab QaF Qag QaL Qaq Qaf Qap QQ Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import Qa3 QDK QdP Qow QY Qao QT QU.
Import Qa23 QBT QaE Qac QJ.
Import Qb9 Qnt QMf.

Import QOn Qjq Qm5 Qoj QoZ Qak QN Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import QAl Qsm Qnb Qjy Qa8Z Qa80 Q5k QfB QcY QbS Qlo Qf7 Qxg QdA QeJ Qc6 Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld Qai QbH Qa1 Qcc Qcy.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import Qa82 QcQc Qb0G QbQk Qf7 Qbog QbZ Qyr.
Lemma exact_site {F}(iter site:state 64 F):
follows_route Yvv YU iter Ylz site ->
exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & q6 & s6 & [= <-] & E6 & q7 & last & [= <-] & E7 & _ & ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start 1 ->Yabh start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->
YawC start ->YayJ start ->
reached QG.entry_call start Qcz.finish_body fin ->2<=clock fin ->reached Qcz.finish_body fin Yc0 u ->
reached Yc0 u(Yh guestFn_htab_union_into)en ->
exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst /\ Ymt en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r & z & Top & Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YaA6 start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
pose proof(Yn _ _ _ _ _ _ Head(Ycf head pre Prefix))as Loop.
destruct(YeF pre On)as(w & G & Nz & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(YaH _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(Yay0 input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(YafU _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YaHd _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YpH head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0 & rec0 & _ & Cur0 & Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yaad input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo & Up).
destruct(YWs start fin rec0 C Fin(eq_trans Kc Cur0))as(kd & Kd & Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as <-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank & (_ & Full)).
pose proof Bank as Bank0.
destruct Bank as(child & rec & tail & root & stack & Ex & N & Ch & Lc & Pk & PB & fp & Fm & Buf).
pose proof(proj1 Ex)as(Ev & Cur & _).
pose proof(Ycz _ _ _ Ex)as Rlo.
pose proof(proj1(YaJ _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo & FcHi & _);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YD fin child)by(unfold YD;rewrite Ke;exact Ev).
destruct(YWs start fin rec C Fin CurF)as(kd & Kd & Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yal7 pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & _ & _ & _ & _ & _ & G0 & _ & Fp & Gp0 & Gp1 & Sc & _).
assert(Chain:YaK pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QNG.YamR fin u _(proj1 Mf)Vu(proj1 QNG.Yak4))as Lu.
destruct(YcsA fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag & Kid & ActU & sn & m & v & ww & Psn & Fsn & Ks & Pre & Skip & Eq).

destruct(exact_site _ _ Route)as(ep0 & ->).
destruct(evaluate(Qcz.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya4 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(Yev _ _ _(YbX0 fin u parent prev Ready Lu))en Ven).
Qed.
End QbVp.

Module QdSU.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1.
Import alignment.

Import QdG QcfY QiJ Qh4.
Import QaI Qaq QXo.
 
Theorem Yk30 {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret k:
mapped s ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->Yaj s tab 40 nodes ->
aligned 3 nodes ->YS tab 88 nodes((cap+1)*32) ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_grow)s=Some k ->
forall C,96<=C -> k+C*room t<=471+C*room s.
Proof.
intros M T H L B End Cap Size Ns A Sep Place Fit Big Run Work C Rate.
pose proof(Yf6Y s t tab cap stride ret k M T(proj1 Cap) (proj2 Cap) (proj1 Size) (proj2 Size)Fit Run Work)as Price.
unfold Ycoc in Price.
destruct(Yf4e s t tab heap nodes cap stride ret(proj1 M)T H L B End Cap Size Ns A Sep Place Fit Big Run)
as(ns & os & hp & _ & _ & _ & Keys & Nodes & Ord & Lim & _ & _ & _ & Ptr & _).
rewrite(YD9 s heap H L),(YD9 t hp Ptr Lim).
clear - Keys Nodes Ord Lim Price Rate.
assert(Units:forall n,YsD n<=n)by(intros n;unfold YsD;lia).
pose proof Units as U.
pose proof(U((cap+1)*stride)).
pose proof(U((cap+1)*32)).
pose proof(U((cap+1)*8)).
assert(D:((cap+1)*(stride+40)) + (1+(w2n Yy-w2n hp)) <= 1+(w2n Yy-w2n heap))by lia.
pose proof(N.mul_le_mono_l _ _ C D)as Pay.
rewrite N.mul_add_distr_l in Pay.
pose proof(N.mul_le_mono_r _ _(((cap+1)*(stride+40)))Rate)as Paid.
lia.
Qed.
End QdSU.

Module QbkG.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Import QcE QsO QuL QgV Qdn Qdt Qbd Qap.
Import Qfi QaF.
Import QcBp.

Import Qad Qae QkN Qme QddL QiJ Qh4.
Import QaI Qaq QdSU Qbfl.
Import alignment.
Definition scratch_room {F}(s:state 64 F)(tab heap:word 64)cap:=
w2n Yy<=w2n tab /\w2n tab+88<=dimword 64 /\exists nodes,
Yaj s tab 40 nodes /\aligned 3 nodes=true /\YS tab 88 nodes((cap+1)*32) /\
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap).
Lemma Yk3Z {F} (s t:state 64 F)tab heap cap stride k:
mapped s -> Ya s(strlit "t")tab -> memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) -> YjO cap stride ->
YjW cap stride ->Yo s heap -> scratch_room s tab heap cap ->w2n heap<=w2n Yy ->
evaluate(Yt0,s)=(None,t) -> source_work YI Yt0 s=Some k -> forall rate,96<=rate ->k+rate*room t<=473+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp B Lim E W rate R12;unfold Yt0 in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_ && _)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(YaQ YI(Yh guestFn_htab_grow)entry)as(j & J);rewrite J in W;injection W as <-.
destruct B as(Hi & End & ns & Slot & A & Sep & Place).
pose proof(Yk30 entry z tab heap ns cap stride _ j M ltac:(reflexivity)Hp Lim Hi End(conj Dc C) (conj Ds S)Slot A Sep Place Fit Big R J rate R12)as Bound.
destruct(negb _)in E;[discriminate E|injection E as <-].
change(2+(j+0)+rate*room z<=473+rate*room entry);lia.
Qed.

Lemma Yk34 {F} (s t:state 64 F)tab heap cap stride ret k:
mapped s -> Ya s(strlit "t")tab -> memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) -> YjO cap stride ->
YjW cap stride ->Yo s heap ->scratch_room s tab heap cap -> w2n heap<=w2n Yy ->
eval s Yza=Some(ValWord(n2w 1)) ->
let p:=Seq(If Yza Yt0 panLang.Skip)Yan2 in
evaluate(p,s)=(Some(panSem.Return ret),t) -> source_work YI p s=Some k -> forall rate,96<=rate ->k+rate*room t<=496+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp Low Lim G p E W rate Rate.
destruct(Yax6 _ _ _ _ _ _(fun a b v R=>Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)E W)
as(u & j & h & Guard & J & End & H & ->).
pose proof(YP _ _ _ _ Guard M)as Mu.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(Yip(If Yza Yt0 panLang.Skip)s u _ ltac:(vm_compute;reflexivity)M Hs Guard eq_refl))as Hu.
pose proof(proj1(Yip Yan2 u t _ ltac:(vm_compute;reflexivity)Mu Hu End eq_refl))as Lt.
pose proof(N.mul_le_mono_l _ _ rate Lt)as Lr.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite Ybn in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite <-Ybn in J;destruct(YaQ YI Yt0 s)as(a & A);rewrite A in J;injection J as <-.
pose proof(Yk3Z _ _ _ heap cap stride _ M T Dc C Ds S Fit Big Hp Low Lim Guard A rate Rate)as Cost.
pose proof(Ye7 _ Yy7 _ _(eq_refl:YdL YvA Yan2=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)+rate*room t<=496+rate*room s);lia.
Qed.
Theorem Yk3y {F} (s t:state 64 F)tab free next heap cap stride ret k:
mapped s -> Ya s(strlit "t")tab ->
(forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) ->
cap<dimword 64 -> YjO cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_node)s=Some k -> YjW cap stride ->Yo s heap ->scratch_room s tab heap cap -> w2n heap<=w2n Yy ->
forall rate,96<=rate -> k+rate*room t<=512+rate*room s.
Proof.
intros M T Fields Small Fits E W Big Hp Low Lim rate Rate.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(N.mul_le_mono_l _ _ rate(proj1(Yip(Yh guestFn_htab_new_node)s t _ ltac:(vm_compute;reflexivity)M Hs E eq_refl)))as Drop.
destruct(Fields _ _(or_introl eq_refl))as(Df & Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc & Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds & Sv).
rewrite YagK in E,W.
destruct(YL8 _ _ _ _ _ _ _ _ E W)as(f & last & a & Read & Body & A & Loc1 & ->).
rewrite(Ydn _ _ _ _ T Df Fv)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord free)s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaS.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(cbn[YG8 eval];rewrite F1;reflexivity).
destruct(YdXM _ _ _ _ _ _ _ G Body A)as(b & Rest & B & ->).
destruct(YL8 _ _ _ _ _ _ _ _ Rest B)as(v & u & c & Read & End & C & Loc2 & ->).
change(eval one(YeB 64)=Some v)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaS.
assert(Test:eval two Yza=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+ pose proof(Yk34 two u tab heap cap stride ret c M T2 Dc Cv Ds Sv Fits Big Hp Low Lim Test End C rate Rate).
rewrite Loc1,Loc2;change(5+(6+(5+c))+rate*room u<=512+rate*room two);lia.
+ destruct(YdXM _ _ _ _ _ _ _ Test End C)as(d & Fin & D & ->).
pose proof(Ye7 _ Yy7 _ _(eq_refl:YdL YvA Yan2=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))+rate*room t<=512+rate*room s);lia.
- assert(G:eval one YG8=Some(ValWord(n2w 1)))by
(cbn[YG8 eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite Ybn in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(YavR,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Ycnw one u R))].
rewrite <-Ybn in A;destruct(YaQ YI YavR one)as(j & J);rewrite J in A;injection A as <-.
pose proof(Ye7 _ Yy7 _ _(eq_refl:YdL YvA YavR=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))+rate*room t<=512+rate*room s);lia.
Qed.
End QbkG.

Module QbIu.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid Qbfl Qh4 QiJ QdG.
Import Qbbo QbkG Q2o Qabf Qa7.
Lemma Yg2L {F} (s t:state 64 F)tab free next cap stride q ret k n heap rate :
YjW cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->floor_ok q=true ->
mapped s -> Ya s(strlit "t")tab -> Ydj s tab free next cap stride -> cap<dimword 64 -> YjO cap stride ->
(forall(entry z:state 64 F)idx,mapped entry -> Ya entry(strlit "t")tab -> memory entry=memory s -> memaddrs entry=memaddrs s -> globals entry=globals s ->
evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->
let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in
forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) -> source_work YI q cont=Some h -> h<=n) ->
let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in
evaluate(p,s)=(Some(panSem.Return ret),t) -> source_work YI p s=Some k ->
k+rate*room t<=2+512+n+rate*room s.
Proof.
intros Big Hp Low Lim C Fl M T Head Fit Sizes Post p E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs & b & ls & rt & val & z & u & j & h & A & L & Call & J & Tail & H & End & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.

pose proof(Yk3y entry z tab free next heap cap stride val j M ltac:(reflexivity)Head Fit Sizes Call J Big Hp Low Lim rate C)as Price.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(Yip(Yh guestFn_htab_new_node)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz.
pose proof(YP _ entry _ _ Call M)as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in * end.
pose proof(N.mul_le_mono_l _ _ rate(proj1(Yip q cont u _ Fl Mz Hz Tail eq_refl)))as Drop.
change(rate*room u<=rate*room z)in Drop.
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
rewrite End;change(2+(j+h)+rate*room u<=2+512+n+rate*room entry);lia.
Qed.
Theorem YdVD {F} (s t:state 64 F)tab heap next cap stride size ret k:
let free:word 64:=n2w 0 in
mapped s -> Ya s(strlit "t")tab -> Ydj s tab free next cap stride ->
Yo s heap -> scratch_room s tab heap cap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 0)%w -> Yj s tab 0=panSem.Word(n2w size) ->
cap<dimword 64 -> size+32<dimword 64 -> YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_leaf)s=Some k -> forall rate,96<=rate ->
k+rate*room t<=643+96*YsD size+rate*room s.
Proof.
intros free Map T Header Hp Low Lim D Len Small Size Fits Large E W.
intros rate C;rewrite Y3K in E,W.
replace(643+96*YsD size)with(2+512+(129+96*YsD size))by lia.
eapply(Yg2L s t tab free next cap stride YZH ret k _ heap rate Large Hp Low Lim C ltac:(vm_compute;reflexivity)Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Hd:Ydj entry tab free next cap stride).
{ intros off w O;unfold Yj;rewrite Dom,Mem;exact(Header off w O). }
assert(Hp':Yo entry heap)by(unfold Yo;rewrite Gl;exact Hp).
destruct Low as(Hi & Rt & _).
assert(Equal:Yj z tab 0=Yj entry tab 0).
{ apply(YjNa entry z tab heap cap stride next idx(proj1 M)Te Hd Hp' Lim Hi Rt Small Fits Large Run).
- rewrite(proj1 WORD_ADD_0);exact Hi.
- intros off O Eq;unfold YFK in O;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yj cont tab 0=panSem.Word(n2w size))by(change(Yj z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yj;rewrite Mem;exact Len).
exact(Yghe cont tab size(YP _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
Theorem Yk3T {F} (s t:state 64 F)tab free next cap stride ret k :
mapped s -> Ya s(strlit "t")tab -> Ydj s tab free next cap stride -> cap<dimword 64 -> YjO cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_new_internal)s=Some k ->
forall heap rate,YjW cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->
k+rate*room t<=557+rate*room s.
Proof.
intros M T Fields Fit Sizes E W heap rate Big Hp Low Lim C.
eapply(Yg2L s t tab free next cap stride YeBL ret k 43 heap rate Big Hp Low Lim C ltac:(vm_compute;reflexivity)M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YP _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(Ye7 YvA Yy7 _ _ YgcH st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QbIu.

Module Qczv.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.

Import Qbbo QuM Qh4 QiJ.
Import QbkG QbIu QOA Qabh.
Theorem Yk3X {F} (s t:state 64 F)tab free next cap stride ret k:
mapped s -> Ya s(strlit "t")tab -> Ydj s tab free next cap stride ->
cap<dimword 64 -> YjO cap stride ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
source_work YI Yo7 s=Some k -> forall heap rate,YjW cap stride ->Yo s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->
k+rate*room t<=653+rate*room s.
Proof.
intros M T Head Fit Sizes E W heap rate Big Hp Low Lim C.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")
[Var Local(strlit "t");Var Local(strlit "d")]Yus)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs & b & ls & sh & val & z & u & j & h & A & L & Call & J & Tail & H & End & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yk3T st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J heap rate Big Hp Low Lim C)as ACost;
pose proof(YP _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye7 YvA Yy7 Yus 93 Ygb2 st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(proj2(Yip(Yh guestFn_htab_new_internal)st z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(Yip Yus st u _ ltac:(vm_compute;reflexivity)Map Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
change(j+rate*room z<=557+rate*room s)in ACost.
rewrite End;change(3+(j+h)+rate*room u<=653+rate*room s);lia.
Qed.
Theorem YdVH {F} (s t:state 64 F)tab heap next cap stride size ret k keys nodes ord pos value:
mapped s -> Ya s(strlit "t")tab -> Ydj s tab(n2w 0)next cap stride ->
Yo s heap -> scratch_room s tab heap cap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 0)%w -> Yj s tab 0=panSem.Word(n2w size) ->
cap<dimword 64 -> size+32<dimword 64 -> YjO cap stride -> YjW cap stride ->
w2n next<=cap ->w2n pos<cap ->Yml s tab keys nodes ord pos size stride cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
source_work YI Yka s=Some k -> forall rate,96<=rate ->
k+rate*room t<=1300+96*YsD size+rate*room s.
Proof.
intros M T Head Hp Low Lim D Cell Small Size Fit Large Bound Ps Lay V E W rate C.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")
[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs & b & ls & sh & val & z & u & j & h & A & L & Call & J & Tail & H & End & ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A.
destruct(FLOOKUP(locals s) (strlit "key"));try discriminate A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YdVD entry z tab heap next cap stride size val j M eq_refl Head Hp Low Lim D Cell Small Size Fit Large Call J rate C)as Leaf.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Bound Ps Lay Call)as(_ & _ & _ & Gz & After & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
destruct(Yip(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl)as(Down & lo & stop & Post & _ & Max).
rewrite(YD9 z stop Post Max),(YD9 entry heap Hp Lim)in Down.
assert(Low2:scratch_room cont tab stop cap).
{ destruct Low as(Hi & R & ns & Slot & A1 & Sep & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
assert(ns=nodes)by(destruct Slot as(_ & X);destruct Ns as(_ & Y);rewrite Y in X;congruence).
subst ns;destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Vn & _).
split;[exact Hi|split;[exact R|exists nodes;split;[exact Vn|split;[exact A1|split;[exact Sep|]]]]].
destruct Place;[left;assumption|right;lia]. }
pose proof(Yk3X cont u tab(n2w 0) (next+n2w 1)%w cap stride ret h
(YP _ entry _ _ Call M)Tc After Small Fit Tail H stop rate Large Post Low2 Max C)as Internal.
change(h+rate*room u<=653+rate*room z)in Internal.
rewrite End;change(4+(j+h)+rate*room u<=1300+96*YsD size+rate*room entry);lia.
Qed.
End Qczv.

Module QdSV.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP.
Import QX4 QkN QnO Qae Qak Qgn QmG QY.
Import QaoU Qbd.
Import QmM Qac.
Import QaJy QbVo Qbfl Qbbo QiJ QuL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbx9 QbkG Qczv QOA QDB Qyr.
Theorem scratch_setup_credit {F} (s t:state 64 F)tail nodes root ret k:
mapped s -> eval s(Ywq 40)=Some(ValWord nodes) -> eval s(Ywq 56)=Some(ValWord root) ->
evaluate(YG9 tail,s)=(Some(panSem.Return ret),t) ->
source_work YI(YG9 tail)s=Some k ->
exists(u fin:state 64 F)h,mapped u /\ Yl u=Yl s /\
FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\
FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YI tail u=Some h /\ room t=room fin /\ k<=13+YbIw+h.
Proof.
intros M Nodes Root E W.
destruct(YL8 _ _ _ _ _ _ _ _ E W)as(n & last & a & Read & Body & A & R1 & ->).
change(eval s(Ywq 40)=Some n)in Read;rewrite Nodes in Read;injection Read as <-.
destruct(YL8 _ _ _ _ _ _ _ _ Body A)as(zero & next & b & [= <-] & More & B & R2 & ->).
destruct(YL8 _ _ _ _ _ _ _ _ More B)as(i & fin & c & Read & Run & C & R3 & ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=eval s(Ywq 56))by(unfold Ywq;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set(entry:=YabW s nodes root)in *.
destruct(Yax6 _ _ _ _ _ _(@YbIv F)Run C)as(u & j & h & Loop & J & End & H & ->).
pose proof(YeBm entry None u j M Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(Y6X(strlit "t")YrD eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y6X(strlit "value")YrD eq_refl entry u _ Loop)I)as Val.
unfold YbAU in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabW in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YP _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+YbIw+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map(fun p=>8+p+(13+YbIw)+(1300+96*YsD size)) (YaNW size).
Theorem scratch_new_key_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) -> size*8<dimword 64 ->
Yaj s tab 56 root -> Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
Yml s tab keys nodes order pos size stride cap ->
scratch_insert_fee size=Some price ->
evaluate(YaaP,s)=(Some(panSem.Return ret),t) ->
source_work YI YaaP s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Wbit(Dr & R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct(YaNW size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+YbIw)+(1300+96*YsD size))=Some price)in Quote.
assert(P:price=8+p+(13+YbIw)+(1300+96*YsD size))by congruence.
destruct(YcOo _ _ _ _ _ _ _ M K Wbit Price E W)as
(cont & z & d & j & Same & D & Bound & Map & Setup & J & R1 & Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in *.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dn & N) & _).
rewrite Same in Setup,J,D,Map.
destruct(scratch_setup_credit st z Yka nodes root ret j Map
(Ydn st tab 40 nodes Ts Dn N) (Ydn st tab 56 root Ts Dr R)Setup J)
as(u & fin & h & Mu & Frame & Tu & Vu & Alloc & H & R2 & Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydj u tab(n2w 0)idx cap stride)by(unfold Ydj,Yj in *;rewrite Mem,Dom;exact Head).
assert(Lu:Yml u tab keys nodes order pos size stride cap)by
(unfold Yml,Yaj,Yj in *;rewrite Mem,Dom;exact Layout).
destruct(YavG cap stride Cap Wide)as(Fit & Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yaj,Yj in *;rewrite Mem,Dom;exact Low).
pose proof Lu as(_ & _ & _ & _ & Sz & _ & (D0 & Len) & _).
pose proof(YdVH u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu
ltac:(unfold Yo;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End QdSV.

Module Qcef.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 QsO Qfi Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QkN QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QuL QaoU Qb6 QmE QhQ QdG.
Import QKv Qbbo Qbx9 QiJ Qh4.
Import QbsX QdSV QbkG QOA.
Definition scratch_compare_fee size:=
match scratch_insert_fee size with Some rest=>YbPL size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "klen") (n2w size) -> size*8<dimword 64 ->
Yaj s tab 56 root -> Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
Yml s tab keys nodes order pos size stride cap ->
scratch_compare_fee size=Some price ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
source_work YI Ysg s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct(scratch_insert_fee size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in *;lia).
eapply(YcLQ s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in *.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Qcef.

Module QdSW.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QsO QkN Qfi Qme.
Import Qbbo Qbfl QbsX QiJ Qh4 QuL.
Import Qbya QbkG QbIu Qcef QOA Qyr QFl.
Lemma scratch_publish_credit {F} (s t:state 64 F)tab heap idx size stride cap ret k rate:
96<=rate ->
mapped s -> Ya s(strlit "t")tab -> Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> Yaj s tab 0(n2w size) ->
cap<dimword 64 -> size+32<dimword 64 -> YjO cap stride -> YjW cap stride ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> source_work YI YrW s=Some k ->
k+rate*room t<=655+96*YsD size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs & b & ls & rt & val & z & u & j & h & A & L & Call & J & Tail & H & Last & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YdVD entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate)as Bound.
pose proof(YP _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ye7 YvA Yy7 _ _ YdN1 st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(Yip(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(Yip q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*YsD size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=
option_map(fun comparison=>18+167189148973+
N.max(5+(655+96*YsD size)) (6+comparison))
(scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yaj s tab 56 root ->
Ydj s tab(n2w 0)idx cap stride -> Yo s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n Yy -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
Yml s tab keys nodes order pos size stride cap ->
scratch_set_fee size=Some price ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k -> forall rate,96<=rate -> k+rate*room t<=price+rate*room s.
Proof.
intros M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct(scratch_compare_fee size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+167189148973+N.max(5+(655+96*YsD size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+167189148973+N.max(5+(655+96*YsD size)) (6+cmp))by congruence.
pose proof Layout as(_ & _ & _ & Width & _ & _ & Len & _).
pose proof(YavG cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64 /\ size+32<dimword 64 /\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YL8 _ _ _ _ _ _ _ _ E W)as(len & u & a & Read & Body & A & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(YL8 _ _ _ _ _ _ _ _ Body A)as(v & mid & b & _ & B & J & R2 & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs & body & ls & sh & val & z & u2 & j & h & Args & L & Call & Cost & Tail & H & R3 & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Price:j<=167189148973).
{ exact(@Ya4y F(Yh guestFn_htab_find_leaf) (2+YAg)167189148973(f_equal(fun p=>fst(fst p))checked_access_prices)YcXt entry _ z j M Call ltac:(discriminate)Cost). }
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(YL8 _ _ _ _ _ _ _ _ Tail H)as(keyptr & last & h1 & _ & End & H1 & R4 & ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YP _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj in *;rewrite Mem,Dom;exact Head).
assert(Hp0:Yo st0 heap)by(unfold Yo;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yaj s tab off w -> Yaj st0 tab off w)by(unfold Yaj,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:Yml st0 tab keys nodes order pos size stride cap)by(unfold Yml,Yaj,Yj in *;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yaj,Yj in *;rewrite Mem,Dom;exact Low).
pose proof(YcJH st0 last ret h1(655+96*YsD size)cmp rate
(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits))
(fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdSW.

Module QdSX.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QsO QkN Qfi Qme.
Import Qbbo Qbfl QbsX QiJ Qh4 QuL.
Import Qbya QbkG QbIu Qcef QOA Qyr QFl.
Import QdSW QaS.
Definition scratch_fee:N:=346042673026.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p /\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F)tab keys nodes ord cap size stride value ret k rate:
Ymt s tab keys nodes ord cap size stride ->

mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)s=Some k ->
k+rate*room t<=scratch_fee+rate*room s.
Proof.
intros(ks & ns & os & pos & next & root & tag & c & (_ & Head & Lay & Slot) & _ & _ & Shape & Next & _ & Min & Cap & Wide & _ & Sizes & Al & Hi & (heap & Hp & _ & Lim) & Place)M T V Rate E W.
assert(Pos:w2n pos<c)by(clear -Shape Min Next;destruct Shape as[(_ & _ & Z)|(_ & N)];lia).
assert(Lo:scratch_room s tab heap c).
{ pose proof Lay as((End & _ & _ & Apart & _) & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
split;[exact Hi|split;[exact End|exists ns;split;[exact Ns|split;[exact Al|split;[exact Apart|]]]]].
destruct Place as[(_ & _ & _ & _ & P)|(_ & _ & B & hp & Ptr & L & _)].
- left;exact P.
- rewrite Hp in Ptr;injection Ptr as <-;right;lia. }
destruct(scratch_sizes _ Sizes)as(p & P & Bound).
pose proof(scratch_set_credit s t tab heap next size stride ks ns os pos c root value ret k p M T V Slot Head Hp Lo Lim Min Next Pos Cap Wide Lay P E W rate Rate)as Cost.
exact(N.le_trans _ _ _ Cost(proj1(N.add_le_mono_r _ _ _)Bound)).
Qed.
End QdSX.

Module Qczw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import Qyr QdSX QjT.
Definition scratch_setters {F} root(start:state 64 F):=forall u,
reached root start YGa u ->exists tab ks ns os c size stride,
code start=Yi /\Ya start(strlit "dst")tab /\Ymt u tab ks ns os c size stride /\ root=Yh guestFn_htab_union_into.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YGa s ->mapped s ->96<=rate ->
evaluate(YGa,s)=(None,t) ->
source_work YI YGa s=Some k ->
k+rate*room t<=346042673036+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")Ybmc(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkY _ _ _ _ Run))]. }
destruct(P s At)as(tab & ks & ns & os & c & size & stride & Code & Dst & Ready & ->).
set(en:=set_locals ls(dec_clock s))in *.
destruct(YapF start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller & key & val & _ & T & K & V & _).
destruct(YaQ YI(Yh guestFn_htab_set)en)as(j & J).
pose proof(deletion_set_credit en z tab ks ns os c size stride(Word val)rv j rate Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold YGa in Work;rewrite Ybn in Work;cbn[work_layer]in Work;unfold Yi4 in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkY _ _ _ _ Run)),Exec,J in Work;injection Work as <-.
change(6+(j+0)+rate*room z<=346042673036+rate*room en);lia.
Qed.
End Qczw.

Module QcQd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import Qczw Qb6 QuL.

Lemma select_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->
evaluate(item_if,s)=(None,t) ->source_work YI item_if s=Some k ->
k+rate*room t<=346042673041+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YGa Skip s w G))as At.
destruct(negb _).
- rewrite <-Ybn in W.
destruct(YaQ YI YGa s)as(j & J);rewrite J in W;injection W as <-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=346042673041+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as <-;injection W as <-.
change(6+rate*room s<=346042673041+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YJS s ->mapped s ->96<=rate ->
evaluate(YJS,s)=(None,t) ->source_work YI YJS s=Some k ->
k+rate*room t<=346042673046+rate*room s.
Proof.
intros P A M Rate E W;rewrite Ybgl in A,E,W.
destruct(Ya3 _ _ _ _ E)as(u & L & R).
rewrite Ybn in W;cbn[work_layer]in W;rewrite L,<- !Ybn in W.
destruct(YaQ YI item_if s)as(j & J).
destruct(YaQ YI Yadh u)as(h & H).
rewrite J,H in W;injection W as <-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(Ye7 YvA Yy7 Yadh 4 eq_refl u _ _ h(YP _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(YbnC Yadh eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=346042673046+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:
scratch_setters root start ->reached root start YBM s ->mapped s ->has_heap s ->96<=rate ->
evaluate(YBM,s)=(None,t) ->source_work YI YBM s=Some k ->
k+rate*room t<=346042673102+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YbCU in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YJS,?st)]=>set(cont:=st)in * end.
destruct(evaluate(YJS,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaQ YI(Yh guestFn_htab_item)entry)as(j & J);rewrite J in W.
destruct(YaQ YI YJS cont)as(h & H);rewrite H in W;injection W as <-.
assert(C:reached root start YJS cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YP _ _ _ _ B M)Rate Q H).
pose proof(Ye7 YvA Yy7(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(Yip(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=346042673102+rate*room s);lia.
Qed.
End QcQd.

Module QddQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import Qczw Qb6 QuL.
Import Qdz QcE QcQd QbiX QaJ5 Q1c Qb3 QtJ Qdx.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBM.
Theorem scan_credit {F} root(start s:state 64 F)count rate:
scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->
Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->
Yga rate s union_scan(union_step+4+346042673106*YHN count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBM).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count /\
exists i,Ya st index_key i /\ fuel=YfG count-YfG i).
refine(paid_early_exit rate root start scan_guard body Inv 346042673102 union_step _ _ _(YHN count)s A M H _).
- apply YFS;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye7 F _ YN6 _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+ exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+ exfalso;exact(Yih body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval & i & Ival & ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as <-;contradiction].
assert(Lt:YfG i<YfG count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yih body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YTR i 1(YfG count)Lt ltac:(rewrite N.add_0_r;unfold YfG;apply N.mod_lt;discriminate))as Step.
exists(YfG count-YfG(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybl bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QddQ.

Module QdSY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import Qczw Qb6 QuL.
Import Qdz QcE QcQd QbiX QaJ5 Q1c Qb3 QtJ Qdx.
Import lemmas.

Import QddQ QAi Qaix Qae.
Definition union_allowance n:=union_step+14+346042673106*n+96*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:
mapped s ->has_heap s ->scratch_setters YA9 s ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qdx.YbV s YA9(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+346042673106*n+96*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work YA9(1+(work+2)))
by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+346042673106*n+96*(1+w2n Yy));unfold work;lia).
apply(YVM YA9 s(1+(work+2)));intros cap A.
pose proof(YsV _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGN union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye7 F _ YN6(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YA9 s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yga 96 entry union_scan(union_step+4+346042673106*YHN count)).
{ apply(scan_credit YA9 s entry count 96 P At M H ltac:(lia));
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B & _).
pose proof(Ya5Y count n Le Small).
destruct H as(low & Floor);pose proof(Ya8R low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QUb QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Q8e Qajq QaG QzJ QLZ Qls Qax QlZ Qa0R QbEq Qap Qh3 Qch QDf QdF.

Import Qb0F.
End QdSY.

Module Q88.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.

Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Open Scope N_scope.
Import Qczw Qb6 QuL.
Import Qdz QcE QcQd QbiX QaJ5 Q1c Qb3 QtJ Qdx.
Import lemmas.

Import QddQ QAi Qaix Qae.
Import Qab Qac Qaa Qyr QdSY QjT Q5k Qt9.
Lemma live_setters {F}(s:state 64 F)tab ks ns os c size stride:
mapped s ->Ya s(strlit "dst")tab ->Ymt s tab ks ns os c size stride ->
scratch_setters YA9 s.
Proof.
intros M Dst Ready u At.
exists tab,ks,ns,os,c,size,stride;split;[exact(proj1 M)|split;[exact Dst|split;[|reflexivity]]].
change(Ymt(Yl u)tab ks ns os c size stride).
refine(YcEH s(fun a=>Ymt a tab ks ns os c size stride) (proj1 M)_ YGa u Ready At eq_refl).
intros entry finish v R Run H.
destruct(YapF s entry tab(proj1 M)Dst R)as(caller & key & val & _ & T & K & V & _).
exact(proj1(Ya3G entry finish tab ks ns os key c size stride(Word val)v H(path_mapped _ _ _ _ M R)T K V Run)).
Qed.
Definition scratch_union_price:=union_allowance YaGA.
Theorem scratch_union_work {F}(s:state 64 F)tab ks ns os c size stride src count:
mapped s ->Ya s(strlit "dst")tab ->Ymt s tab ks ns os c size stride ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=YaGA ->
Qdx.YbV s YA9 scratch_union_price.
Proof.
intros M Dst Ready Src Cell Small.
refine(union_credit_work s src count YaGA M _(live_setters s tab ks ns os c size stride M Dst Ready)Src Cell Small eq_refl).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hpinfo & _).
destruct hpinfo as(hp & H & Bounds);exists 0,hp;split;[exact H|lia].
Qed.
End Q88.

Module Qaa8.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Import QaGK QaVd Qkr Qcr QaP QaJ Q9B Qab QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld QbH Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ QaYg Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qlo Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Import QKE Qbop QbQR QbVp Q88 QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem scratch_inside_rounds:YyE YU(Yh guestFn_htab_union_into)scratch_union_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yekp(YaI _ _ Yh1(YaI _ _ Ybg1(YaI _ _ Ydh Yf7))))).
intros input ctxt s0 k(Price & D & Open & Facts & Meter & _) (result & last & Top & _ & Ztime)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YcH _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:YUu start(0+1))
by(intros q Late R;exact(YIE input ctxt s0 k(0+1)D(YiU _ _ Setters)
(proj1(Yn2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUu start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Ybdi input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YbrC input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:YawC start).
{ intros head pre Hd Px On Late Op.
pose proof(YaH _ _ _ _(Qc6.Ycf head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:YayJ start).
{ intros head pre Hd Px On Late Dn;exact(YayI input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YdTJ s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin & u & Fin & Vu & Ven).

pose proof(Yn _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcz.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(YaH _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YetM input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src & count & Src & Cell & Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late Vu Ven)as(dst & keys & nodes & ord & cap & size & stride & Dst & Ready).
exact(scratch_union_work en dst keys nodes ord cap size stride src count Men Dst Ready Src Cell Small r t j Run Good Work).
Qed.
End Qaa8.

Module QaaW.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qh4 Qws QVZ.


Import QzL Qkr QbL0 QG9.
Import Q87 Q88.
Definition scratch_given:=List.app Yi8[(strlit "htab_union_into",scratch_union_price)].

 
Definition scratch_mc_tail m:=YdL(YaZ m)Ywg.
Definition scratch_merge_tail_flat:N:=Eval vm_compute in match scratch_mc_tail(Yeg scratch_given)with Some n=>n|None=>0 end.
Definition scratch_mc_body m:=region_quote(Yb3H scratch_merge_tail_flat) (fun _ _=>None) (YaZ m)Y1s.
Definition scratch_merge_flat:N:=Eval vm_compute in match scratch_mc_body(Yeg scratch_given)with Some n=>n|None=>0 end.
Lemma scratch_merge_checked:let m:=Yeg scratch_given in
andb(Qt9.Yg1(scratch_mc_tail m)scratch_merge_tail_flat)
(Qt9.Yg1(scratch_mc_body m)scratch_merge_flat)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaZ Yeg normal_quote_using Ywg.

Theorem scratch_merge_reached {F} root(start:state 64 F):
List.Forall(Ycg root start)scratch_given ->
(forall s,reached root start YdGp s ->Qdx.YbV s Yrt YaIy) ->
Ycj root start Y1s scratch_merge_flat.
Proof.
intros G Log.
pose proof(YRn _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)scratch_merge_checked)as[H1 H2].
pose proof(Qt9.YhP _ _ H1)as Tail;unfold scratch_mc_tail in Tail.
pose proof(Qt9.YhP _ _ H2)as Quote;unfold scratch_mc_body in Quote.
refine(Yabo(Yb3H scratch_merge_tail_flat) (fun _ _=>None)_
(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)
Env _ _ _ _ Quote).
- apply Y3M;rewrite YeMs;intros q a[E|[]];injection E as <- <-.
intros s r t k At M.
refine(Ye6u Yrt Ywg YaIy scratch_merge_tail_flat s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YSo root start _ _ Env Ywg scratch_merge_tail_flat(YVN _)_ u rr tt jj _ _).
+ change(YdL(YaZ(Yeg scratch_given))Ywg=Some scratch_merge_tail_flat);exact Tail.
+ exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+ exact(YP _ _ _ _ L M).
- unfold Y1s;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7.
Definition new_given:=(strlit "incorporate_child_on_success",scratch_merge_flat)::Yi8.
Definition Yk3J:N:=Eval vm_compute in match exit_cost(Yeg new_given)with Some n=>n|None=>0 end.
Print scratch_merge_flat.
Print Yk3J.


Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
End QaaW.

Module QddR.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import Qbd.
Import Qac.
Import QbVo.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.

Import QKv Qd0 Qid QsO QkN Qfi Qme.
Import Qbbo Qbfl QiJ Qh4 QuL.
Import QcQa Qbx9 QbsX Qbya QlZ Qar.
Import Qa4 QddM QcD QaIA Qdk Qra QaG.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qgn QY QQ Qay QaH Qrp Qdx QgP QmG QaZz QbFk QFl Qdn.
Import Qb6.
Import QcD Qcpk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma small_deletion n:YkQ n ->
forall root:word 64,root<>n2w 0 ->
exists fee,Y99(YMl root(n*8))n=Some fee /\fee<=60720.
Proof.
intros W root NZ;unfold YMl,Ya51;destruct(bool_decide(root=n2w 0))eqn:C;[apply bool_decide_spec in C;contradiction|].
destruct W as[[->|[->|[->| ->]]]| ->];vm_compute;eexists;split;first[reflexivity|discriminate].
Qed.
Lemma YjMV n:YkQ n ->exists fee,Y99 24 n=Some fee /\fee<=60720.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;eexists;split;first[reflexivity|discriminate]. Qed.
Theorem YlFj {F}(s:state 64 F)hp r:
YKf s hp r ->Qdx.YbV s(Yh guestFn_htab_del)60720.
Proof.
intros Ready out t k E Good W.
pose proof Ready as(M & T & Hp & Lim & Base & Width & S8 & Data).
destruct Data as(Half & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Before & Shape).
pose proof Lay as(_ & _ & _ & _ & _ & Len & _ & _ & Nodes & _).
assert(Fit:Yas r+32<dimword 64)by(destruct Width as[[->|[->|[->| ->]]]| ->];vm_compute;reflexivity).
destruct Shape as[(_ & Empty & _)|(_ & root & tag & (Index & _))].
- destruct(YjMV _ Width)as(fee & Q & Le);refine(N.le_trans _ _ _ _ Le).
refine(YevA s(Yv r)_ 24 fee out t k _ _ T _ Fit _ Q E Good W).
+ unfold YbcN;rewrite(proj1 M);vm_compute;reflexivity.
+ unfold YcrQ;rewrite(proj1 M);vm_compute;reflexivity.
+ exact(Ydn _ _ _ _ T(proj1 Len)(proj2 Len)).
+ intros ls entry Te;exact(YfS5 entry _ Te Empty).
- destruct Index as(_ & _ & _ & _ & _ & _ & Root & (Tree & Top & _) & _).
assert(NZ:root<>n2w 0)by(intro Eq;specialize(Before root Top);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(small_deletion _ Width root NZ)as(fee & Q & Le);refine(N.le_trans _ _ _ _ Le).
refine(Ygva s _ _(array_nodes(table_arrays_at r))root live tag fee out t k M T Fit _(fun _=>conj Tree Top)Q E Good W).
intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];[exact Len|exact Nodes|exact Root].
Qed.
End QddR.

Module Qcn1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.
Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Import Qa2 QeS QaQd QLn QG5 Qj8 Qbfl.


Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YgsD {F} root(start:state 64 F)rate p fee:=forall s t k,
reached root start p s ->mapped s ->evaluate(p,s)=(None,t) ->
source_work YI p s=Some k -> k+rate*room t<=fee+rate*room s.
Lemma bind_credit {F} root(start:state 64 F)rate name sh e q fee:
YgsD root start rate q fee ->
YgsD root start rate(Dec name sh e q) (1+operand_steps e+fee).
Proof.
intros B s t k A M E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:H;[|discriminate E].
set(entry:=set_locals _ s)in *;rewrite <-Ybn in W.
destruct(YaQ YI q entry)as(j & J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> <-;injection W as <-.
assert(C:reached root start q entry)by(eapply reached_child;[exact A|eapply QJ.dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]).
pose proof(B entry u j C M R J)as L;change(room entry)with(room s)in L;change(1+operand_steps e+j+rate*room u<=1+operand_steps e+fee+rate*room s);lia.
Qed.
End Qcn1.

Module Qczx.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Qau6 Qcn1 QbiX QaQd Qh4 QiJ QG5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaOY fee:=31+N.max 60728 fee.
End Qczx.

Module Qb6S.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Qau6 Qcn1 QbiX QaQd Qh4 QiJ QG5.
Import Qczx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeCT fee n:=restore_pass+7+YaOY fee*n+12*2952790017.
End Qb6S.

Module Q4n.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.
Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Import Qa2 QeS QaQd QLn QG5 Qj8 Qbfl.
Import QddR Qb6S Qczx QA7 Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.




Definition YRm:=YeCT 60723 524288.


Eval vm_compute in YRm.
End Q4n.

Module QddS.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaGK QaVd Qkr Qcr QaP QaJ Q9B Qab QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld QbH Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ QaYg Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qlo Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Local Definition round_names:list funname:=Eval vm_compute in grow_preparation 30(source_callees YU).
Local Definition in_round(f:funname):bool:=existsb(fun g=>bool_decide(f=g))round_names.
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition Yfle(f:funname):bool:=in_round f &&negb(bool_decide(f=strlit "state_restore")).
Example round_restore_routes:
forallb(Yxh[strlit "finish_child";strlit "frame_epilogue"]restore_body_mark Yfle)(functions guestAst)=true /\
excludes_site restore_body_mark Yfle YU=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YgYU {F}(s en:state 64 F):code s=Yi ->reached YU s(Yh guestFn_state_restore)en ->
exists b u,(b=Qcz.finish_body \/ b=Yh guestFn_frame_epilogue) /\ reached YU s b u /\reached b u(Yh guestFn_state_restore)en.
Proof.
intros C At;destruct round_restore_routes as(R1 & R2).
destruct(Yw1 _ _ _ R1 YU s _ en C R2 At eq_refl)as(f & c & x & args & b & ls & rt & Nm & Ac & Here & Enter & In).
exists b,(set_locals ls(dec_clock x));split.
- unfold named in Nm;cbn[existsb]in Nm;rewrite Bool.orb_false_r in Nm;apply Bool.orb_true_iff in Nm.
pose proof Enter as(vs & _ & Look & _).
destruct Nm as[H|H];apply bool_decide_spec in H;subst f.
+ left;assert(Fn:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcz.finish_body,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(YN _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
+ right;assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],((Yh guestFn_frame_epilogue),One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(YN _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
- split;[|exact In];eapply reached_child;[exact Ac|].
destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Enter.
Qed.
End QddS.

Module QdSZ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLn Qj8 QaC QaY Qac.

Import QG5 QdG Qay QaH Qh4 QiJ QeS.
Lemma Yec6 {F} name sh e p(s t:state 64 F)k:
evaluate(Dec name sh e p,s)=(None,t) ->source_work YI(Dec name sh e p)s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(p,set_var name v s)=(None,u) /\ t=YcP s u name /\ source_work YI p(set_var name v s)=Some j /\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in *;rewrite <-Ybn in W.
destruct(YaQ YI p entry)as(j & J);rewrite J in W.
destruct(evaluate(p,entry))as[r u]eqn:R;injection E as -> <-;injection W as <-.
exists v,u,j;auto 8.
Qed.
Theorem Yk5x {F}(s t:state 64 F)log n k:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
source_work YI journal_body s=Some k ->
let i:=(n-n2w 1)%w in let slot:=YgA log i in
exists en fin j,source_work YI YbaK en=Some j /\ k=19+j /\ w2n i+1=w2n n /\Ya en(strlit "r")slot /\
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(Yj s slot 8)) /\
memory en=memory s /\code en=code s /\Yl en=Yl(set_global journal_key(ValWord i)s) /\globals en=globals s |+(journal_key,ValWord i) /\
reached journal_body s YbaK en /\evaluate(YbaK,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros J N Pos Run Work;cbn zeta;rewrite YddM in Run,Work.
destruct(Ya3 _ _ _ _ Run)as(mid & Dec & Tail).
rewrite Ybn in Work;cbn[work_layer]in Work;rewrite Dec,<-Ybn in Work.
destruct(YaQ YI Yhlv mid)as(j0 & J0);rewrite J0 in Work;injection Work as <-.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
set(i:=(n-n2w 1)%w)in *;set(u:=set_global journal_key(ValWord i)s)in *.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yec6 _ _ _ _ _ _ _ Tail J0)as(r & after & j1 & Er & Tr & -> & J1 & ->);rewrite(YaHY u log i Ju Nu)in Er;injection Er as <-.
set(slot:=YgA log i)in *;set(a:=set_var(strlit "r")(ValWord slot)u)in *.
destruct(Yec6 _ _ _ _ _ _ _ Tr J1)as(tab & endtab & j2 & Et & Tt & -> & J2 & ->).
assert(R:Ya a(strlit "r")slot)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as <-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in *.
destruct(Yec6 _ _ _ _ _ _ _ Tt J2)as(key & fin & j & Ek & Tk & -> & J3 & ->).
assert(Rb:Ya b(strlit "r")slot)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(YbR6 b slot 8 key Rb Ek)in Tk,J3.
exists(set_var(strlit "key")(Val(Yj b slot 8))b),fin,j.
split;[exact J3|split;[change(1+(4+(6+(3+(5+j))))=19+j);lia|]].
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold Yj;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite YddM;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(YaHY u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite <-(YbR6 b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QdSZ.

Module QdS0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Import Qaad Qd3 QaP QaY Qdf.
Import Qa5s QaC Qh3 QdF QLZ QCF.
Import Parameters.
Import Qc0 QaJv QaIA QlZ Qar Qdk QiJ Qh4 QdG Qay QaH QJ.
Import Qa2 QeS QaQd QLn QG5 Qj8 Qbfl.
Import QA7 QddR QXp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YlcZ {F}(s t:state 64 F)hp row k rate:
YKf s hp row ->12<=rate ->
evaluate(Ycdg,s)=(None,t) ->
source_work YI Ycdg s=Some k ->
k+rate*room t<=60728+rate*room s.
Proof.
intros Ready0 Rate Run Work;pose proof Ready0 as(M & Ts & Ptr & L & R).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YbAy(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkY _ _ _ _ Run))]. }

destruct(YYK _ _ _ Look)as(tab & key & val & -> & T & K & V).
set(en:=set_locals ls(dec_clock s))in *.
destruct(YaQ YI(Yh guestFn_htab_set)en)as(j & J).
assert(Ready:YKf en hp row).
{ split;[exact M|split;[|exact(conj Ptr(conj L(YGK s en hp row eq_refl R)))]].
unfold YbAy in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite Ts in Args.
destruct(eval s(Var Local(strlit "key")))in Args;[|discriminate Args].
destruct(eval s(Ya04 24))in Args;[|discriminate Args].
injection Args as Eq _ _;rewrite Eq;exact T. }
pose proof(YdWB en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(Ye6x _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold Ycdg in Work;rewrite Ybn in Work;cbn[work_layer]in Work;unfold Yi4 in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkY _ _ _ _ Run)),Exec,J in Work;injection Work as <-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.

Lemma YlcQ {F}(s:state 64 F)hp row:YKf s hp row ->
Qdx.YbV s YcEE 60723.
Proof.
intros(M & Ts & Ptr & L & R).
apply(YaGI s(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]60720).
intros vs b ls rt Args Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ts in Args.
destruct(FLOOKUP(locals s)(strlit "key"))in Args;[|discriminate Args];injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
apply YlFj with(hp:=hp)(r:=row);split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact L|eapply YGK;[|exact R];reflexivity]]]].
Qed.
Lemma YlcP {F}(s t:state 64 F)hp row k rate:
YKf s hp row ->12<=rate ->
evaluate(YbaK,s)=(None,t) ->source_work YI YbaK s=Some k ->
k+rate*room t<=8+60728+rate*room s.
Proof.
intros Ready Rate E W;pose proof(proj1 Ready)as M;unfold YbaK in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s Ycdf)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _);rewrite <-Ybn in W.
- destruct(YaQ YI Ycdg s)as(j & J);rewrite J in W;injection W as <-.
pose proof(YlcZ s t hp row j rate Ready Rate E J).
change(7+j+rate*room t<=8+60728+rate*room s);lia.
- destruct(YaQ YI YcEE s)as(j & J);rewrite J in W;injection W as <-.
pose proof(YlcQ s hp row Ready _ _ _ E ltac:(discriminate)J).
assert(Same:room t=room s).
{ unfold room,YwO;rewrite(YbD(strlit "heap_ptr")_(Ybw _ 10)YcEE ltac:(vm_compute;reflexivity)s t _(proj1 M)E);reflexivity. }
rewrite Same;change(7+j+rate*room s<=8+60728+rate*room s);lia.
Qed.
End QdS0.

Module QddT.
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
Import QaA QgD QalQ Qpa QaNl QTB Qas QY QU QzN QuV QrK Qj8 QdL QQ Qaoq Qac Qb9A QAv QbN6 QbSK QaNm QHP QaR QN Qar Qad QcC.
Import QT QxQ Qim Qjo QkQ Qaq Qa2 QhU.
Import Qb9 Qb2W QcFw QaD.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QdSZ QdS0 Qh4 QiJ QeS QlZ QaH Qay.
Theorem YgjT {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv k:
let builder:=BuilderKeyBuffer buf in
mapped w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->source_work YI journal_body(dec_clock w)=Some k ->
k+12*room u<=60755+12*room w.
Proof.
intros builder Mw LiveW Guard Nz B Work.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(Yaj1 w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(Yk5x(dec_clock w)u log count k Jl Count ltac:(lia)B Work)as(en & fin & j & J & -> & _ & _ & T & K & _ & _ & FrEn & Gl & _ & Run & FrU).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H & Al & Lim & _).
assert(Floor:YPF(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(YBL w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(Yv q));unfold sourceBase in Low;lia. }
pose proof(Yc8D w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.

destruct Target as(h0 & row & P & Addr & Row & _).
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(h0=h)by(unfold Yo in He,P;rewrite He in P;now injection P);subst h0.
assert(Ready:YKf en h row)by(exact(conj Men(conj(eq_trans T(f_equal(fun a=>Some(ValWord a))(eq_sym Addr)))(conj P(conj Lim(proj1 Row)))))).
pose proof(YlcP en fin h row j 12 Ready(N.le_refl _)Run J)as Paid.
assert(Same:room en=room w)by(unfold room,YwO;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(End:room u=room fin)by(unfold room;rewrite(f_equal(@globals _ _)FrU:globals u=globals fin);reflexivity).
rewrite End,<-Same;lia.
Qed.
End QddT.

Module QddU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import Qa5 QJ QiJ Qh4.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Theorem Yj27 {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Ych C root start body terminal ->
(forall s n v r t k,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->reached root start body(dec_clock s) ->mapped s ->has_heap s ->
evaluate(body,dec_clock s)=(r,t) ->(r=None \/ r=Some panSem.Continue) ->
source_work YI body(dec_clock s)=Some k -> k+C*room t<=price+C*room s) ->
(forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n /\inv u m|_=>0<n end) ->
forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->
Yga C s(While g body) (terminal+YI(While g body)+(YI(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as -> _;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaQ YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X & Y);change(room(dec_clock s))with(room s)in X.
rewrite <-Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;cbn[owed resumes]in X;
try solve[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j I G Nz(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;

destruct next as(m & smaller & next);
destruct(YaQ YI(While g body)u)as[h Hw];
destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YP _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2 & Y2);
rewrite Hw in W;injection W as <-;split;[nia|exact Y2].
Qed.
End QddU.

Module QbVq.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Qau6 Qcn1 QbiX QaQd Qh4 QiJ QG5.
Import Qas QddT Qb6S Qczx Q4n QddU Qi8 QuV QeS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdBX {F}(s:state 64 F):=forall x,witer journal_guard journal_body s x ->
exists bs pl rows n bo arr tx log buf address msg fence first prior,
YqY x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior.
Theorem live_loop {F} (s:state 64 F):
YdBX s ->mapped s ->has_heap s ->
Yga 12 s YEQ(restore_pass+4+YaOY 60723*YCO s).
Proof.
intros P M Hp.
refine(Yj27 12 YEQ s journal_guard journal_body(fun st n=>n=YCO st /\ witer journal_guard journal_body s st)
60755 restore_pass _ _ _(YCO s)s(reached_root _ _)M Hp(conj eq_refl(wi0 _ _ _))).
- apply YFS;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye7 F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x m v r t k(_ & Wi)G Nz R Map Heap E[->| ->]W.
+ destruct(P x Wi)as(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & prior & Lv).
exact(YgjT x t bs pl rows n bo arr tx log buf address msg fence first prior v k Map Lv G Nz E W).
+ exfalso;exact(Yih journal_body eq_refl(dec_clock x)t _ E).
- intros st n v res u _ Map(-> & Wi)Guard Nz Pos Run Nt.
assert(Positive:0<YCO st).
{ destruct(Yaj1 st v Guard Nz)as(snap & len & S & L & Less);unfold YCO,Ya in *;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+ exfalso;exact(Yih journal_body eq_refl(dec_clock st)u _ Run).
+ exists(YCO u);split;[exact(YcVc(dec_clock st)u v Map Guard Nz Run)|split;[reflexivity|eapply wi1;[exact Wi|exact Guard|exact Nz|lia|exact Run|auto]]].
Qed.
Theorem live_work {F}(s:state 64 F):
YdBX s ->mapped s ->has_heap s ->
YCO s<=524288 ->
Qdx.YbV s(Yh guestFn_state_restore)YRm.
Proof.
intros P M Hp Bound r t k E Good W.
pose proof(live_loop s P M Hp)as B.
assert(H:room s<=2952790017)by(destruct Hp as(low & h & A & _ & Z);rewrite(YD9 s h A Z);change(w2n Yy)with 2952790016;lia).
pose proof(N.mul_le_mono_l _ _(YaOY 60723)Bound)as L;unfold YRm,YeCT.
change(evaluate(Seq YEQ(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YEQ(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W;destruct(evaluate(YEQ,s))as[[res|]u]eqn:Loop in E,W.
- injection E as <- <-;rewrite <-Ybn in W;destruct(YaQ YI YEQ s)as(j & J);rewrite J in W;injection W as <-.
pose proof(proj1(B _ _ _ Loop Good J));change(1+j<=restore_pass+7+YaOY 60723*524288+12*2952790017);lia.
- rewrite <-Ybn in W;destruct(YaQ YI YEQ s)as(j & J);rewrite J in W;injection W as <-.
pose proof(proj1(B _ _ _ Loop ltac:(discriminate)J));change(1+(j+2)<=restore_pass+7+YaOY 60723*524288+12*2952790017);lia.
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
Import extra.
Import alist.
Import QaA QgD Qas QT QdI QQO Qv2 QaKA QaD Qdf Qj8 QQ QbN7 QN QaO QcC.
Import Qpa Qb9 QalQ Qac Qad Qi8.
Open Scope N_scope.
Theorem payment_undo_work {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yau en ->YbH bs tx log bo arr floor ->
Yrm en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
Qdx.YbV en(Yh guestFn_state_restore)YRm.
Proof.
intros builder M Links(Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv).
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }

refine(live_work en _ M _(remaining_capacity en rn N Cap)).
- intros w Wi;exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,prior.
exact(Yak2 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi).
- destruct Rt as(hp & old & fresh & warm & Ptr & _ & Lim & _).
exists 0,hp;exact(conj Ptr(conj(N.le_0_l _)Lim)).
Qed.
End QbVq.

Module Qcn2.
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
Import QaA QgD QaFi QaHy Qab5 Qae7 Q2r QafQ QafR Q45 Q6g Qb9 Qpa Qas QY QT QU QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj Qj8 QQ Qbq QJ Qac Qag QaFK Q6i QaHE QaON Qabi Q4w QaPu QaP5 QeX Qi8 QN Qbh QgS QcC.
Import Parameters.
Import SourceSemantics.
Import QbVq Q4n Qa4Q Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma live_entry_credit {F}(x y:state 64 F):
mapped x ->YaRf x ->Yl y=Yl x ->
YbV y(Yh guestFn_state_restore)YRm.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Geo & Live)Eq.
refine(payment_undo_work y bs pl rows n bo arr tx log buf address msg fence first floor _
(Yb8 x y Eq Links)Geo
(Y6v x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Eq Live)).
change(mapped(Yl y));now rewrite Eq.
Qed.
Lemma parked_entry_credit(x y:T)frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
YPB x frames bs pl rows n bo arr tx log buf msg fence first ->
Yl y=Yl x ->YbV y(Yh guestFn_state_restore)YRm.
Proof.
intros M Links Geo((address & Live) & _)Eq;refine(live_entry_credit x y M _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End Qcn2.

Module Qceg.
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
Import QOn QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet.
Import QS7 QaY QwM QmL Qac.

Import QRb Q1S Qyl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QAU QdF.
Definition YlFk {F}(e u:state 64 F):=
Yl u=Yl e \/exists en z exn,Yl en=Yl e /\
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")exn),z) /\Yl u=Yl z.
Lemma YgUI {F}(e u:state 64 F)q args:
code e=Yi ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "state_restore")args ->
YlFk e u.
Proof.
intros C R Here.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
clear P R.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(w & Test & Pa & Ra)];[notsite Here|].
destruct(negb _)in Pa,Ra.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
adv Pa Ra Here.
destruct(tif _ _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|(ww & T & Pb & Rb)];[notsite Here|].
destruct(negb _)in Pb,Rb.
2:{ destruct(lreach_first _ _ _ _ Rb)as[(_ & ->)|(? & ? & Bad & _)];[left;reflexivity|inversion Bad]. }
adv Pb Rb Here.
destruct(lreach_first _ _ _ _ Rb)as[(-> & _)|(p & x & Edge & Rx)];[notsite Here|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ Rx)as[(-> & _)|(p' & x' & Edge' & Rx')];[notsite Here|].
inversion Edge';subst.
- destruct(lreach_first _ _ _ _ Rx')as[(_ & ->)|(? & ? & Bad & _)];[|inversion Bad].
right.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(Exception _ _),_) |- _ =>
destruct En as(vals & _ & Look & _);cbn[code set_var set_locals]in Look;
rewrite C in Look;lookup_merge_table_body Look(Yh guestFn_create_finish);
do 3 eexists;split;[|split;[exact Run|reflexivity]];reflexivity end.
- exfalso;pose proof(Yfo _ _ _ _ _ _ Rx' Here)as I;vm_compute in I;exact I.
Qed.
End Qceg.

Module QdS1.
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
Import QaA QgD QaFi QaHy Qab5 Qae7 Q2r QafQ QafR Q45 Q6g Qb9 Qpa Qas QY QT QU QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj Qj8 QQ Qbq QJ Qac Qag QaFK Q6i QaHE QaON Qabi Q4w QaPu QaP5 QeX Qi8 QN Qbh QgS QcC.
Import Parameters.
Import SourceSemantics.
Import QbVq Q4n Qa4Q Qdx.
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
Import Qao Qcn2 Qceg Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma caught_any {F}(s en z h:state 64 F)child err:
mapped s ->YD s child ->Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
Yl h=Yl z ->
YLC s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Ae:YD en child)by(change(YD(Yl en)child);rewrite Pre;exact A).

destruct(Ybcp en child z err Me Ae Run)as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals _ _)End)(eq_trans G(f_equal(@globals _ _)Pre)))
(conj(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D(f_equal(@memaddrs _ _)Pre)))
(conj(eq_trans(f_equal(@be _ _)End)(eq_trans B(f_equal(@be _ _)Pre)))_))).
intros a H;rewrite(f_equal(@memory _ _)End:memory h=memory z),<-(f_equal(@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.

Lemma caught_any_credit(s en z h y:T)child frames err bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YG child ->YD s child ->
Yau s ->YbH bs tx log bo arr floor ->
Ycn s bs tx msg fence first frames ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
Yl h=Yl z ->
YPB s frames bs pl rows n bo arr tx log buf msg fence first ->
Yl y=Yl h ->YbV y(Yh guestFn_state_restore)YRm.
Proof.
intros M Fr Act Links Bounds Reserve Pre Run Caught Park Eq.
destruct Reserve as(owns & Rt & Seg);destruct Park as((address & Live) & Sep).
pose proof(caught_any s en z h child err M Act Pre Run Caught)as Fee.
destruct(Yahl s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }

destruct(Ybxi s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
refine(live_entry_credit h y Mh _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj(Lh Links)(conj Bounds L)).
Qed.
Theorem finish_undo_site(s u y:T)q args child frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YG child ->YD s child ->
Yau s ->YbH bs tx log bo arr floor ->
Ycn s bs tx msg fence first frames ->
YPB s frames bs pl rows n bo arr tx log buf msg fence first ->
lreach(Yh guestFn_finish_child)s q u ->YJ q(strlit "state_restore")args ->
Yl y=Yl u ->YbV y(Yh guestFn_state_restore)YRm.
Proof.
intros M Fr Act Links Geo Seg Park Path Here Eq.
destruct(YgUI s u q args(proj1 M)Path Here)as[Direct|(en & z & exn & Pre & Run & Caught)].
- exact(parked_entry_credit s y frames bs pl rows n bo arr tx log buf msg fence first floor M Links Geo Park(eq_trans Eq Direct)).
- exact(caught_any_credit s en z u y child frames exn bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Pre Run Caught Park Eq).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import panProps.

Import QbKV QbHP QaFV.
Local Opaque evaluate Yi guestAst.


Import HostMemory.
Import Qak6.
Import Lia.
Import Qbbi QafG Qabi Qv2 QcQ QaM8 Qaa.


Import Qa4Q QaL5 QaJ1 Qbbh QaGj Qch Qax Qp7 Qiv Qap QdI Qao QJ Qac QQ.
Local Abbreviation RS:=(state 64 HostMemory.HostMemory).
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(YqF restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaE(YhI restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Import QbV QPx QNG QaJ1.
Local Example restore_lexical_scope:
List.forallb(YaE Yatj(Ydv YcQp))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_restores(s:T)child frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YG child ->YD s child ->
Yau s ->YbH bs tx log bo arr floor ->
Ycn s bs tx msg fence first frames ->
YPB s frames bs pl rows n bo arr tx log buf msg fence first ->
Ycj(Yh guestFn_finish_child)s(Yh guestFn_state_restore)YRm.
Proof.
intros M Fr Act Links Geo Seg Park x r t k Path Mx.
destruct(Ygb _ _ _ unique_restore_decl restore_parents(Yh guestFn_finish_child)s x _(proj1 M)
ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)
as(p & u & At & Edge & [Bad|(f & args & ls & rt & Fn & Here & Call & ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yatj p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct finish_lexical_scope as(_ & C & B).
pose proof(YOv _ _ _ _ _ _ restore_lexical_scope C B(proj1 M)At Mark)as Lex.
exact(finish_undo_site s u(set_locals ls(dec_clock u))p args child frames bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Links Geo Seg Park Lex Here eq_refl r t k).
Qed.
End QdS1.

Module QcQe.
Import QgD Qap.
Import Qaj3 QbxB QaFK Q6i Qacw QaGD Qje Qi0 QauK Qlc QnF Qbj Qa5 Qya QiS QiR Qa3 Qjq QU QcW QaL Qvk Qcf Qas QdA.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QbEr Qbof Qbqe Qcc Qbh Qf7 QaGD.
Import QT QJ QdS1 Q4n.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.



Theorem history_undo_budget start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall en,reached driver head Qcz.finish_body en ->Ybt en log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)) ->
forall x a ep en z result child rec parent prev rest,
QbE.driver_prefix head x ->Yal Yap x=true ->lower+1<=clock x ->
live_history L head x ->L x ->Yl a=Yl x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x ->
Yaco x ->YaK x child rec((parent,prev)::rest) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
reached driver head Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(result,z) ->lower<=clock z ->
Ycj(Yh guestFn_finish_child)en(Yh guestFn_state_restore)YRm.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest
Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank & Keys) & Packet & _ & Journal).
pose proof(path_mapped _ _ _ _ M(Ycf head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(Yb8 x a Same(proj2(proj1 Lx)))
(YiB _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)
as(EpLinks & Protected & _).
pose proof(Yb8 ep en Entry EpLinks)as Links.
pose proof(Yn3 x a en(Ymc x a Same)
(Yn3 a ep en Protected(Ymc ep en Entry)))as High.
destruct(YWR start x ep en Bank Test Entry High)
as(kid & slot & par & prev0 & kind & pm & tail & Parent).
pose proof Parent as(Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & RoomP & Act & Cur & Link).
pose proof Current as(A & B & Spill);pose proof Chain as(C & D & Spill0).
rewrite C in A;injection A as <-;rewrite D in B;injection B as <-.
pose proof(Ylb x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(YcTv start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park & Ready).

destruct Ready as(_ & ev & r & p & pr & k & m & (Ev & R & _) & (P0 & P8 & _) & _ & _ & _ & _ & _ & _ & _ & Seg & _).
unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-;rewrite Cur in R;injection R as <-.
rewrite(proj1 Link)in P0;injection P0 as <-;rewrite(proj1(proj2 Link))in P8;injection P8 as <-.
exact(finish_restores en kid((parent,prev)::nil)bs pl rows n bo arr tx log buf msg fence first floor Me Fc Act Links Geo Seg Park).
Qed.
End Driver.
End QcQe.

Module QcQf.
Import QT QJ Q4n QcQe.
Import QgD Qap.
Import Qaj3 QbxB QaFK Q6i Qacw QaGD Qje Qi0 QauK Qlc QnF Qbj Qa5 Qya QiS QiR Qa3 Qjq QU QcW QaL Qvk Qcf Qas QdA.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QbQj QbEr Qbof Qcc Qbh Qf7 QaGD.
Import Qbog QaZj Qa0t Qec QtY QaIw Q7G Qbj Qa5 Qjy QbG Qa1 QAB Qbqe Qai QdA QbE Qp8 QbH QG Qcx QagA QafG QX1 Qu5.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=
exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,
Yaut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head /\
YjL head(cut+1)(YacF bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Import QaZ QaV.
Definition undo_driver_heads(start:T)lower:=forall head x,
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->lower+1<=clock x ->YbL start x ->
Yaco x /\
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->Ycj Qcz.finish_body en(Yh guestFn_state_restore)YRm).

Definition undo_driver_dispatch_at(x:T)lower:=(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->Ycj Qcz.finish_body en(Yh guestFn_state_restore)YRm).

Theorem undo_driver_active_site input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->
forall head x,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->cut+1<=clock x ->Yaco x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut) ->
undo_driver_dispatch_at x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(Yd3 _ _ _ _ _ Route)as Path.
pose proof(Y4b _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)
as(bo & arr & pl & rows & n & bs & ws & msg & tx & log & buf & dir & floor & fence & first & packet & stop & owns & Pack & Fuel).
destruct(YcH _ _ _ U0 P0)as(U & P).
destruct(Ya1O bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)
D U P Seeds Pack Fuel)as(Keep & Heads & _).
destruct(Keep x Pre On Tick)as(Hist & Live).
destruct(Heads x Hist On Tick)as(Active & Storage).
pose proof Pack as((Site & Origin & M) & (_ & Nib & Sponge & Low & Floor & PL & Bound & Geo & Room) & _ & Cover & _).
assert(HeapWords:forall enS,reached driver head Qcz.finish_body enS ->Ybt enS log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx & Lx).
refine(history_publication_heap input ctxt s0 k cut Qcz.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcz.finish_body enS ->Ybt enS log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
YpY).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx & Lx).
refine(YV2 input ctxt s0 k cut Qcz.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(Yn _ _ _ _ _ _ Site HereS)Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcz.finish_body enS ->Ybt enS log ->
Yjp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\YpY u v /\Yau v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygo start Qcz.finish_body enS).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YGG input ctxt s0 k cut Qcz.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin
(Yn _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Ycf head x Pre)as Loop.
destruct(YeF x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YbcD _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a & f & _ & Same & Epi & Test & End).
assert(Eq:Yl en=Yl f)by(transitivity(Yl(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(history_undo_budget bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest
Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq
(Yn _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.

Theorem undo_driver_from_active input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->
(forall head x,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->cut+1<=clock x ->YbL start x ->
Yaco x /\(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut)) ->
undo_driver_heads start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved & Data).
split;[exact Saved|].
exact(undo_driver_active_site input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.

Import QgD Qap.
Import Qaj3 QbxB QaFK Q6i Qacw QaGD Qje Qi0 QauK Qlc QnF Qbj Qa5 Qya QiS QiR Qa3 Qjq QU QcW QaL Qvk Qcf Qas QdA.
Import QbE QjU QTz Qpa Qbsf Qae7 Qep.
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
Import Qb9 QY QdI Qcz QZ QaE Qc6 QQ QaQ Qcy Qab QcO QJ QaW Qac QaFV Q5v Qmk QaH7 Qmz QcU Qic QjA Qaa QN Qaz QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Import QbQj QbEr Qbof Qcc Qbh Qf7 QaGD.
Import Qbog QaZj Qa0t Qec QtY QaIw Q7G Qbj Qa5 Qjy QbG Qa1 QAB Qbqe Qai QdA QbE Qp8 QbH QG Qcx QagA QafG QX1 Qu5.

Import QbIa Qps Qqb Qnb QEo QCN QnE QBg QzK QmW QcY Qlo QaN.

Import QbLx Qave QbgB Qhq.

Import QaIy.
Theorem undo_driver_from_saved input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YcLq start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.

apply(undo_driver_from_active input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply YcLp;exact(Saved head x At Pre On Time Bank)|].
exact(YcYH input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QcQf.

Module QdS2.
Import QT QJ Q4n QcQe.
Import QcQf.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import Qa4P.
Open Scope N_scope.
Theorem undo_driver_from_dispatch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YcAg start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(undo_driver_from_saved input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YdUN input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Ydob input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open & Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start)
(Yn _ _ _ _ _ _ At(Ycf head x Pre)))as Mx.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc & u & b & n & Pc & Byte & Call & _ & End & _)].
- exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia QZ Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN QY Qcc Qgw Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import QaR5 QSU Q6b BBCopy QmK QwI.
Import QaE.
Import Qboh.
Open Scope N_scope.
Theorem undo_driver_after_reads input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUO start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_from_dispatch input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(YdUX input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(Yn _ _ _ _ _ _ H(Qc6.Ycf head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YeF x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(classic(YbM(dec_clock x)y j))as[Step|Go].
{ exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaH _ _ _ _(Qc6.Ycf head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(YbhL input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev & rec & tail & root & stack & Ex & Nest & Ch & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(YadP b))as[Plain|Other].
- destruct(YdUM input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(YaaT input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base & n & (G0 & ev0 & rec0 & E & _ & Al & _) & Cap).
assert(Pay:Y6c x).
{ split;[exists n;split;[exact G0|unfold Ybzh;lia]|].
intros child A;unfold YD in A,E;rewrite E in A;injection A as <-;exact Al. }
destruct(YHh _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(Ycvv x site Pay eq_refl Ready)as(Copy & Store & _).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64
(Yy5 start site cut M(Yad _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & _ & _ & Journal).
destruct(Journal Pre Here site eq_refl)as((hp & old & fresh & warm & _ & _ & Max & B & T & F & Msg & EndHeap & Ptr & _) & _).
change(w2n Yy)with scratchStart in Max.
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(YdUB input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qgw Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QZ QaE QaR5 QSU Q6b BBCopy QmK QwI QY QbQ QaWV QPf Qatb Q6W.
Import QaUR.
Open Scope N_scope.
Theorem undo_driver_after_memory input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUI start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_reads input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(YdUZ site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Ch & _ & _ & Buf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(YdUH input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qgw Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QZ QaE QaR5 QSU Q6b BBCopy QmK QwI QY QbQ QaWV QPf Qatb Q6W.
Import QaUR Qatc Qba0 QeJ Qxg QcK QdL Q1w Qga Qbv.
Import Qb50.
Open Scope N_scope.
Theorem undo_driver_after_log input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
saved_log_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_memory input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & ((_ & Full) & _) & _).
destruct(Full ev rec tail C)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yab site ev)by exact Bf.
destruct(Yub site ev Buf Arena(Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(Ybo site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydp site ev)as Al.
destruct(YarU start site u root stack ev rec tail l(w2n b)_ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank & _).
apply(YEe x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YcrK start site u root stack ev rec tail l(w2n b)_ _ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(Yzf ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import Qiy QbF Qb1 Qm3 QjF Qca Qa1 QaqF Qa3z Qa2i QbK Qia Qa7 QaQ QbE QdA QaBK Qaa Qc6 Qbj Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qjp QaGm Qdi Qor.
Import QaRo Qcy QaN QAl QCN QQB QuO QjU Qje QtY Qas Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QaE QaR5 QSU Q6b BBCopy QmK QwI QaWV QPf Qatb Q6W.
Import QaUR Qatc Qba0 Qxg QcK QdL Q1w Qga Qbv.
Import Qb50 QdI.
Import QTS Qd6 Qbe Qa1V Qxu QaVh Qaqw QaGx QaWQ QY QT QU QeO Qel QZ QFC QaV Qnf Qazr Qa6 QEi QaH Qac QVO Qis QiU QEZ Qa3 Qay Qk5 Qaz Qby QhH.
Import QUk Qb4x.
Import Qkh Qart QbjZ QbYP QlJ Qgw Qfq Qb8 QeJ QFB Qy3 QEK QaK Qap QbQ Qaj QuH QGB QaD QhE QQ QbS Qbp QqM Qab QJ QfY Qag QW4 Qb4Q QeX QjA QaG QN Qaq QG Qae.
Import QbsE.
Open Scope N_scope.
Theorem undo_driver_after_transient input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUV start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_log input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & _ & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(Rt & _ & Before & After & _ & _ & _ & J & Cap).
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YdUW input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first
D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN Qcc Qgw Qjp QaGm Qor.
Import QaRo Qcy QaN QAl QQB QuO QjU Qje QtY QaG Qas Qap Qcx.
Import Qboh Qj2 QaBZ QbjR QSC QjM QjI Qqd QZ QaE QaR5 QSU Q6b BBCopy QmK QwI QY QbQ QaWV QPf Qatb Q6W.
Import QaUR Qatc Qba0 QeJ Qxg QcK QdL Q1w Qga Qbv.
Import QbsE Qcyb Qcyc QacP QvG QeD QCN Qdi.
Import QbLy.
Open Scope N_scope.
Theorem undo_driver_after_self input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
saved_self_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_transient input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H(Qc6.Ycf head x Pre)))as Mx.
destruct(YaQ YI YU(dec_clock x))as(j & Work).
destruct(YdUs(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(C:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YaH _ _ _ _(Qc6.Ycf head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YdIC input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open
(YaaT input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)
as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & Ix & Target).
pose proof(Yfh x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfS bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YbkK input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words & _).
apply(YEe x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(YdUP input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(Yzf ev rec i Fe Gap Choice))
(YIO site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN QJ QG QaK Qai Qan Qa6 QbS Qp1 Qgf QdN QaBZ Qel QLW QhE QQ Qaj Qab QEZ QW4 QjY QaW Qaa Qag QaVi QbOM QVG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaBK Qec Qps Qqb Qnb Qhq QbLy Qcc Qmz QeJ QuH QeX Qb9 QjA QbQ QlB QbT7 QZ QanK Qfq.
Import Qb51.
Open Scope N_scope.
Theorem undo_driver_after_accounts input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUo start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_self input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycn site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yef(Yl x)p ptr len);rewrite <-Eq;exact Item. }
assert(Ba:Yab site ev)by(change(Yab(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yiw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(Yc0L input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post & Obs & _).
apply(YEe x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yzf ev rec i Fe Gap Choice)as(Unt & Hand).
exact(YdUp input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr
D Acc Site U P ltac:(lia)Floor Order Nest(Ycz site ev rec Ex)
(conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear)
(YIO site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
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
Import QN QJ QG QaK Qai Qan Qa6 QbS Qp1 Qgf QdN QaBZ Qel QLW QhE QQ Qaj Qab QEZ QW4 QjY QaW Qaa Qag QaVi QbOM QVG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaBK Qec Qps Qqb Qnb Qhq QbLy Qcc Qmz QeJ QuH QeX Qb9 QjA QbQ QlB QbT7 QZ QanK Qfq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QjY Qa4j Qa5u Qart QL4 Qgw Qfq QeJ Qan QaK QZ Qf7 QaE QbQ Qaj QhE Qp1 QMB QbHp QbHq QdN QQ Qa6 QbS Qbp Qgf QqM Qab Qai QJ Qac Qag Qb4R Qbr6 QbPK QeX QN QEZ QG Qet.
Import Qb51 QclQ Qcyd Qa4o.
Import Qboi.
Open Scope N_scope.
Theorem undo_driver_after_extcopy input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUw start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_accounts input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycn site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(Ya1 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(Yef(Yl x)p ptr len);rewrite <-Eq;exact Item. }
assert(Ba:Yab site ev)by(change(Yab(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yiw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yc0O input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post & Obs & _).
apply(YEe x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yzf ev rec i Fe Gap Choice)as(Unt & Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_ & Top & _).
rewrite Yq in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YdUx input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr
(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand
(YIO site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN Qbp Qah QaK Qba QjA QK8 QJ QT Qac Qa3 Qao Qj9 Qbiv QG Qb8 Qap QdN Qai QvU QbQ BBCopy Qaw Qjf QY QQ Qaj QlJ QuH Qab QaJl Qby Qaz QGB Qc8 QaNz QaBZ QZ QanK Qfq QW4 Qag Qsb Qaa Qga QEj QblK QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak QaqF QaRo QaE QmK QaUR QaBK Qec Qps Qqb Qnb Qhq Qboi QbS Qcc Qmz QeJ Qi0 QaAs QRi.
Import QbsF.
Open Scope N_scope.
Theorem undo_driver_after_sload input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUE start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_extcopy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & Storage).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(YaDx input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site(proj2 L) (proj1 StorageSite))as(Head & _).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qba QjA QK8 Qa3 Qao Qj9 Qbiv QG Qb8 QdN Qai QvU QbQ BBCopy Qaj QlJ QuH Qab QaJl Qby Qaz QGB Qc8 QaNz QaBZ QanK QW4 Qag Qsb Qaa Qga QEj QblK QaQ QbE Qa5 QaIy Qlo QAl QaqF QaRo QmK QaUR QaBK Qec Qps Qqb Qnb Qhq Qboi Qmz QeJ Qi0 QaAs QRi.
Import QbsF QZP Qgd QiT Qho Qy9 QaGm Qsg QaXj.
Import Qma QLW Qpx Qb9 Qave Qa5w Qel Qgw Qia Qjf Qfq Qf7 Qcc QaE QaL QbS QcO Qcf Qni QmP Q8x Qkf Qjp QnQ.
Import Qdi QJ Qbj Qaw QbwK Qazo QdA QaWV QPf Qor.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QbEs.
Open Scope N_scope.
Theorem undo_driver_after_short input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
YdUG start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_sload input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaQ YI YU(dec_clock x))as(j & Work).
destruct(classic(YbM(dec_clock x)y j))as[Step|Go].
{ exact(Yayi input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(YdE2(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Yer site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No
(YAn(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(YwX _ W)as(J & Ji & _).
exfalso;exact(Ybik b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev & rec & tail & root & stack & Live0 & Nest & Spill & _).
pose proof(proj1 Live0)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:Ydo site u ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(YaqZ site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YD site ev)in Ev;unfold YD in Active,Ev;rewrite Ev in Active;injection Active as <-.
exact(YatK site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YEe x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(Yzf ev rec i Fr Gap I)as(A & C).
exact(proj2(YaKY site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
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
Import Qah Qba QjA QK8 Qa3 Qao Qj9 Qbiv QG Qb8 QdN Qai QvU QbQ BBCopy Qaj QlJ QuH Qab QaJl Qby Qaz QGB Qc8 QaNz QaBZ QanK QW4 Qag Qsb Qaa Qga QEj QblK QaQ QbE Qa5 QaIy Qlo QAl QaqF QaRo QmK QaUR QaBK Qec Qps Qqb Qnb Qhq Qboi Qmz QeJ Qi0 QaAs QRi.
Import QbsF QZP Qgd QiT Qho Qy9 QaGm Qsg QaXj.
Import Qma QLW Qpx Qb9 Qave Qa5w Qel Qgw Qia Qjf Qfq Qf7 Qcc QaE QaL QbS QcO Qcf Qni QmP Q8x Qkf Qjp QnQ.
Import Qdi QJ Qbj Qaw QbwK Qazo QdA QaWV QPf Qor.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QbEs QbQl Qu4 Qsq QbsE.
Import Qk4 Qcye.
Import QbUN.
Open Scope N_scope.
Theorem undo_driver_after_store input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
dispatch_ready 85(Ywo cut)start cut ->YdUR start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(undo_driver_after_short input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(YwX _ W)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & Storage).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(Yir start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YdUQ input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak
D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem undo_driver_from_launches input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
dispatch_ready 85(Ywo cut)start cut ->dispatch_ready 255 Yvt start cut ->YdUD start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(undo_driver_after_store input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yao1 in W;cbn[List.In]in W|-*;intuition lia. }
destruct(YwX _ W)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YdUu input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia)
(Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words & Slots).
exact(YEe x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qba QK8 Qa3 Qao Qj9 Qbiv Qb8 QdN QvU QbQ BBCopy QlJ QuH QaJl Qby Qaz QGB Qc8 QaNz QaBZ QanK QW4 Qag Qsb Qga QEj QblK QAl QaqF QaRo QmK QaUR Qboi Qmz QeJ Qi0 QaAs QRi.
Import QbsF QZP Qgd QiT Qho Qy9 Qsg QaXj.
Import Qma QLW Qpx Qb9 Qave Qa5w Qel Qgw Qia Qjf Qfq Qf7 Qcc QaE QbS QcO Qcf Qni QmP Q8x Qkf Qjp QnQ.
Import Qdi Qaw QbwK Qazo QaWV QPf Qor.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC Qdr QaF QaJ Qbd.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import Qyf QcE.
Import Qdu QbN.
Import QAI QaY.
Import Qok.
Import QbEs QbQl Qu4 Qsq QbsE.
Import QbUN Qa3k Qur QuX QbgB QbUL Qbh QaL QIK QcW QkL QjA Qk4 QaR.
Import QN QG QJ QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA Qca Qak QaK Qac QaBK Qai Qec Qps Qqb Qnb Qhq Qa58 Qab Qaa Qc6 QQ Qaj QaH Qay QaGm.
Import lemmas.
Import Qa4P.
Import QN Qbp Qiy QQ QbF Qb1 Qm3 QjF Qel Qca Qa1 QaK Qac QaqF QaH Qay QaV Qa3z Qa2i Qag QbK QeO Qia QZ Qa7 QJ QG QaQ QbE QdA QaBK Qaj Qaa Qc6 Qab Qbj QbS Qbq.
Import Qbac Qjf Qa60 QxK QcL Qap Qaw Qae Qfq Qb8 Qau QaL Qvk.
Import QaXj QanK Qaqy Qa8t Qa8u Qa5A Qa26 QjJ QaWa QI4 QQQ QRg Qsg QuN QY Qcc Qgw Qjp QaGm Qdi Qor.
Import QaT5.
Open Scope N_scope.
Theorem undo_driver_from_publications input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
Yf1 start cut ->Yf1 start(cut+1) ->
dispatch_ready 85(Ywo cut)start cut ->dispatch_ready 255 Yvt start cut ->YXS start cut ->YatA start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(undo_driver_from_launches input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & _).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first
(fun z=>exists owns,YZ z bs tx msg fence first owns /\YiM head msg owns)
H(fun _ A=>A))as(_ & _ & _ & Route & _).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yc2Y start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result
(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdS2.

Module QcQg.
Import QT QJ Q4n QcQe.

Import QbUP.
Import QYo.
Import Qqu Q0Y Qbqf Qps.
Import Qb52.
Import Qbg2 QaGC Qa8U.
Import QaXb.
Import QbIc Q0j QbZ6 QmW Qbkm QbZ5 Q8Q.

Import QbUR.
Import QbZ7 Qb54.
Import QaT6 Q8W QX6.
Import QXT QAr Q1B.
Import Qur Qgd QuD QPM.
Import QTe QFR.
Import QbZ9 Qkm.
Import QbQn QbUM QEo QbHs Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgj Qmp Qfm Qhq Qku Qb2 QvS QwD Qkq QMw QuC QvU Qjw QaN Qc6 QCK QZr QeP Qk4 QcB QLf Q8j Q6I QbUQ Qbg3 Qmm QX6 Q7f QaB5 Qps Qk1 QaNG QapO QPF QbQm QPn Q2E QaBr QbId QPZ Qajy QkF Qai Qkx Qe6 Qfg Qeo QjQ QJ Qec Qxd Qi1 Qcx QcY Qaa QN QYT Qxj Q3w QFr Qk8 Qx5 QG Qlo Qsq QwP QUZ QnM Qu4 Qju QkB Q7Y QbQn Qms QFJ Qlz.
Import Qq5 QpU Qga Qlg Qph QvW QhR Qcy.
Import Q0J.
Import Qqb QNB.
Import Qb55 Qcdv Qcm3.
Import Qbu2 Qcm4 Qcm7 Qcm8 Qcm9 Qcna QbdU Qcnb Qcdw.
Import QvQ QuD QaT5.
Import Qwr QcQf QdS2.
Open Scope N_scope.
Lemma undo_driver_at_later_cut input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
Ymz start(lower+1) ->YTL start lower ->
Yp0 start(lower+1) ->YAs start(lower+1) ->
YzN start(lower+1) ->Ybhg start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start U P Hist(Warm & Roll & _)Light Paid Cr Memory.
intro In.
destruct(YcH _ _ _ U P)as(Up & Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_ & _ & Meter) & Sites) & _ & NextRoll & _).
destruct(Sites In)as((Seeds & _) & _ & _ & Heads & _).
pose proof Light as(_ & _ & Destroy & _ & _ & Writes & Core).
pose proof(YbvW input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(Ybig input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(undo_driver_from_publications input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy
(YcVQ input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch)
(YcwF input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.

Lemma meter_history_undo_driver input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
meter_steps start ->Ypg start ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start Steps(T & Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core & Se & _) & Sender & Create & Self & Transient & Storage & _ & Logs & Destruct & Writes).
pose proof(Yagk start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(YcH _ _ _ U P)as(Up & Pp).
assert(Paid:YAs start(lower+1)).
{ exact(Ycaz input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(undo_driver_at_later_cut input ctxt s0 k lower D U P HistL(proj2(Full lower U P))
(conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.



Import QYo.
Import Q0Y.
Import Q0j.

Import Qps Qkm Qms.
Import QTe QFR QXT QAr Q1B.
Import Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS QwD Qkq QeP Qk1 QkF Qai Qkx Qe6 Qfg Qeo QjQ QJ Qec Qxd Qi1 QcY QFr Qx5 QwP Qu4 Qju QkB QNB.
Import Qk4 QFJ QCK Qxj Qsq QvU QuC Qmp.
Import Q0J.
Import QaN Qqb Qwr QMR Qms Qaa QN.
Import Q3p Q3y Q3G Q3E.
Import Qbok Qbqi QaYg Qbkq Qbqj QbiO.
Import QzK QmW Qbg5 Qbkr Qbfa Qbfc QaqF Qavo QaM8 Qa1t Qawf QbcD QPn QalY Qa5 Qa1 Qbj QaQ QbE.
Import Qbmj.
Import Qbag.
Import QbdU Qgd Qk8.
Import QCB.
Import Qb6p.
Import QcnC.
Import Qgi Qgl.
Import QkJ QhM QKE.
Import Qau Qcx QdC QcB.
Theorem covered_undo_driver_heads:covered_starts(fun _ _ s0 k=>1<=k -> undo_driver_heads(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YdXC input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)
as(Sites & Steps & Later & Arrays & Merge).
assert(Metered:Qwr.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core & Sender & Create & Self & Transient & Storage & Paid & Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(YcH _ _ _ U P)as(U1 & P1).
apply(Ybc8 input ctxt s0 k(lower+1+1)D U1 P1).
refine(Yb3Q input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_ & _ & _ & _ & _ & _ & Pay & _).
exact Pay.
}
pose proof(YbXK input ctxt s0 k D Metered)as History.

destruct(Ydh input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M & Sites0 & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites0))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
exact(meter_history_undo_driver input ctxt s0 k 0 D Metered History U1 P1).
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaGK Qa3y QaVd Q82 Qkr Qch Qax Qcr QaU Qjb QaP QaJ Q9B Qab QaF Qag QaL Qaq Qaf Qap QQ Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import Qa3 QDK QdP Qow QY Qao QT QU.
Import Qa23 QBT QaE Qac QJ.
Import Qb9 Qnt QMf.

Import QOn Qjq Qm5 Qoj QoZ Qak QN Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import QAl Qsm Qnb Qjy Qa8Z Qa80 Q5k QfB QcY QbS Qlo Qf7 Qxg QdA QeJ Qc6 Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld Qai QbH Qa1 Qcc Qcy.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import Qa82 QcQc Qb0G QbQk Qf7 Qbog QbZ Qyr.

Import QbVp QcQf Q4n.
Theorem finish_undo input ctxt s0 k(fin:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start 1 ->undo_driver_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->
YawC start ->YayJ start ->
reached QG.entry_call start Qcz.finish_body fin ->2<=clock fin ->Ycj Qcz.finish_body fin(Yh guestFn_state_restore)YRm.
Proof.
intros D start Heads Price(r & z & Top & Ztime)U P Live Stop Fin Fclk.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YaA6 start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
pose proof(Yn _ _ _ _ _ _ Head(Ycf head pre Prefix))as Loop.
destruct(YeF pre On)as(w & G & Nz & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(YaH _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(Yay0 input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(YafU _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YaHd _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YpH head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0 & rec0 & _ & Cur0 & Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yaad input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo & Up).
destruct(YWs start fin rec0 C Fin(eq_trans Kc Cur0))as(kd & Kd & Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as <-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank & (_ & Full)).
pose proof Bank as Bank0.
destruct Bank as(child & rec & tail & root & stack & Ex & N & Ch & Lc & Pk & PB & fp & Fm & Buf).
pose proof(proj1 Ex)as(Ev & Cur & _).
pose proof(Ycz _ _ _ Ex)as Rlo.
pose proof(proj1(YaJ _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo & FcHi & _);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YD fin child)by(unfold YD;rewrite Ke;exact Ev).
destruct(YWs start fin rec C Fin CurF)as(kd & Kd & Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yal7 pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & _ & _ & _ & _ & _ & G0 & _ & Fp & Gp0 & Gp1 & Sc & _).
assert(Chain:YaK pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(exact_site _ _ Route)as(ep0 & ->).
destruct(evaluate(Qcz.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya4 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact Ready.
Qed.
End QcQh.

Module QdS3.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Import QaGK QaVd Qkr Qcr QaP QaJ Q9B Qab QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld QbH Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ QaYg Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qlo Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Import QKE Qbop QbQR QbVp Q88 QbZ.
Import QcQg Q4n QcQh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_finish:YyE Qcz.finish_body(Yh guestFn_state_restore)YRm.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Yb9 _ _ _(YaI _ _ covered_undo_driver_heads(YaI _ _ Yh1(YaI _ _ Ybg1(YaI _ _ Ydh Yf7))))).
intros input ctxt s0 k(Price & D & Open & Facts & Meter & _) (result & last & Top & _ & Ztime)fin LF.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YcH _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:YUu start(0+1))
by(intros q Late R;exact(YIE input ctxt s0 k(0+1)D(YiU _ _ Setters)
(proj1(Yn2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUu start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Ybdi input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YbrC input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:YawC start).
{ intros head pre Hd Px On Late Op.
pose proof(YaH _ _ _ _(Qc6.Ycf head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:YayJ start).
{ intros head pre Hd Px On Late Dn;exact(YayI input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(evaluate(Qcz.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(YaH _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).

exact(finish_undo input ctxt s0 k fin D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late).
Qed.
End QdS3.

Module Qceh.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Import QaGK QaVd Qkr Qcr QaP QaJ Q9B Qab QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld QbH Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Import QKE Qbop QbQR QbVp Q88 QbZ.
Import QcQg Q4n QcQh.
Import Qb5Z QaYg QmV Qlo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcOy(start: state 64 HostMemory.HostMemory):=forall head pre child,
reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->Yal Yap pre=true ->
2<=clock pre ->YD(dec_clock pre)child ->~YWZ(dec_clock pre) ->
Y1n(dec_clock pre)child.
Theorem Yfpj:covered_starts(fun _ _ s0 k=>YcOy(set_clock k s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ybg1(YaI _ _ Ydh Yf7)))).
intros input ctxt s0 k(D & Open & Facts & Meter & _)head pre child At Pre On Time Ev Need.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YcH _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:YUu start(0+1))
by(intros q Late R;exact(YIE input ctxt s0 k(0+1)D(YiU _ _ Setters)
(proj1(Yn2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).

pose proof(YaH _ _ _ _(Qc6.Ycf head pre Pre))as Bd.
change(clock pre<=clock head)in Bd.
destruct(classic(YpH head))as[Done|Live].
- destruct(YayI input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 At Done Pre On ltac:(lia))as(Root & ->).
change(2<=clock head)in Time.
set(cut:=clock head-2).
assert(Bound:cut<=clock start)by(unfold cut;pose proof(YaH _ _ _ _ At);lia).
assert(Higher:YC QG.entry_call start(cut+1) /\YB QG.entry_call start(cut+1)).
{ split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y). }
exact(proj2(YeJL input ctxt s0 k cut D Meter Bound(proj1 Higher)(proj2 Higher))head child At ltac:(unfold cut;lia)Done Root Ev Need).
- destruct(YdP8 start head pre 2(Open head At ltac:(lia)Live)Pre On Time)
as(_ & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & frames & floor & J & Bounds & St & _).
exact(YeF9 _ bs pl rows n bo arr tx log buf msg fence first frames floor child J Bounds St Ev).
Qed.
End Qceh.

Module Qb6T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.

Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.

Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Definition Yerd:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_first].
Example epi_route:unique_route Yerd(invokes_name(strlit "frame_epilogue"))YU Qep.epilogue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfUr {F}(iter site:state 64 F):
code iter=Yi ->follows_route Yerd YU iter Qep.epilogue_call site ->
Yl site=Yl iter.
Proof.

intros Code(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & _ & ->).
assert(S1:s1=Ya2 iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Eq:site=mid)by(inversion E5;reflexivity).
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_ |- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as <-;discriminate Eq end. }
destruct(YaQ YI Ygf(Ya2 iter))as(j & W).
destruct(YaBe _ _ j Step W)as[(_ & Same & _)|(pc & u & n & _ & Call & N & Last & _)].
- rewrite Eq;exact Same.
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 iter)pc)u n Code Call N);unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcP,Ya;cbn[set_var set_locals locals res_var];repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End Qb6T.

Module QddV.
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
Import QaA QgD QaFi QaHy Qab5 Qae7 Q2r QafQ QafR Q45 Q6g Qb9 Qpa Qas QY QT QU QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj Qj8 QQ Qbq QJ Qac Qag QaFK Q6i QaHE QaON Qabi Q4w QaPu QaP5 QeX Qi8 QN Qbh QgS QcC.
Import Parameters.
Import SourceSemantics.
Import QbVq Q4n Qa4Q Qdx.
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
Import Qao Qcn2 Qceg Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Import SourceSemantics Parameters.
Import panProps.
Import QbKV QbHP QaFV.
Import HostMemory.
Import Qak6.
Import Lia.
Import Qbbi QafG Qabi Qv2 QcQ QaM8 Qaa.
Import Qa4Q QaL5 Qbbh QaGj Qch Qax Qp7 Qiv Qap QdI Qao QJ Qac QQ.
Import QbV QPx QNG QaJ1.
Import QaE Qak QaWO Qceh Qb6T Qnb QbE Qbj Qau6 Qb6S Qj8 QmV.
Import QaQ Qa5 Q4n.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma unmodified_credit(s:T)w: mapped s ->Ya s(strlit "snap")w ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
YbV s(Yh guestFn_state_restore)YRm.
Proof.
intros M Snap J r t k E N W.
pose proof(restore_work s t r k M E N W)as L.
assert(Zero:YCO s=0).
{ unfold YCO,Ya in *;rewrite J,Snap;cbn[ValWord];lia. }
rewrite Zero,N.mul_0_r in L;eapply N.le_trans;[exact L|unfold YRm,YeCT;lia].
Qed.
Lemma choose_epilogue(start head pre en y:T)flag w:
YcOy start ->reached QG.entry_call start driver head ->
QbE.driver_prefix head pre ->Yal Yap pre=true ->2<=clock pre ->
mapped en ->Yl en=Yl(dec_clock pre) ->Yl y=Yl en ->
eval en(Ya7(strlit "ev")160)=Some(ValWord flag) ->flag<>n2w 0 ->
eval en YaRc=Some(ValWord w) ->Ya y(strlit "snap")w ->
YbV y(Yh guestFn_state_restore)YRm.
Proof.
intros Dirty At Prefix On Late M Eq Entry Flag NZ Snap Hw.
assert(My:mapped y)by(change(mapped(Yl y));rewrite Entry;exact M).
destruct(classic(FLOOKUP(globals y)journal_key=Some(ValWord w)))as[Same|Diff].
{ exact(unmodified_credit y w My Hw Same). }
change(eval(Yl en)(Ya7(strlit "ev")160)=Some(ValWord flag))in Flag.
change(eval(Yl en)YaRc=Some(ValWord w))in Snap.
rewrite Eq in Flag,Snap.
assert(Child:exists child,YD(dec_clock pre)child).
{ unfold YD. change(eval pre(Ya7(strlit "ev")160)=Some(ValWord flag))in Flag.
unfold Ya7,Yfl in Flag;cbn[eval extra.OPT_MMAP]in Flag.
change(globals(dec_clock pre))with(globals pre).
destruct(FLOOKUP(globals pre)(strlit "ev"))as[[[child]| |]|];try(exists child;reflexivity);try discriminate Flag.
}
destruct Child as(child & Ev).
assert(Need:~YWZ(dec_clock pre)).
{ intros[No|(v & SnapshotRead & J)].
- change(eval(Yl(dec_clock pre))(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)))in No;rewrite Flag in No;injection No as H;exact(NZ H).
- change(eval(Yl(dec_clock pre))YaRc=Some(ValWord v))in SnapshotRead.
rewrite Snap in SnapshotRead;injection SnapshotRead as <-;apply Diff;rewrite(f_equal(@globals _ _)(eq_trans Entry Eq):globals y=globals(dec_clock pre));exact J. }
destruct(Dirty head pre child At Prefix On Late Ev Need)as(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Geo & Live & _).
refine(live_entry_credit(dec_clock pre)y _ _(eq_trans Entry Eq)).
- change(mapped(Yl(dec_clock pre)));rewrite <-Eq;exact M.
- exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QddV.

Module QdS4.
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
Import QaA QgD QaFi QaHy Qab5 Qae7 Q2r QafQ QafR Q45 Q6g Qb9 Qpa Qas QY QT QU QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj Qj8 QQ Qbq QJ Qac Qag QaFK Q6i QaHE QaON Qabi Q4w QaPu QaP5 QeX Qi8 QN Qbh QgS QcC.
Import Parameters.
Import SourceSemantics.
Import QbVq Q4n Qa4Q Qdx.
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
Import Qao Qcn2 Qceg Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QX0 QdI Qau QbC Qan Qaj QQ Qai Qdp QJ QMf QbdK Qa7t Qu5 QN QG Qaz QdZ.
Import QX1 Qah3 QaaF QaNC QaR6 QcU QaR Qaq QU Qb9 Qh5.
Import QT QcC.
Import Qad Qae Qab.
Import SourceSemantics Parameters.
Import panProps.
Import QbKV QbHP QaFV.
Import HostMemory.
Import Qak6.
Import Lia.
Import Qbbi QafG Qabi Qv2 QcQ QaM8 Qaa.
Import Qa4Q QaL5 Qbbh QaGj Qch Qax Qp7 Qiv Qap QdI Qao QJ Qac QQ.
Import QbV QPx QNG QaJ1.
Import QaE Qak QaWO Qceh Qb6T Qnb QbE Qbj Qau6 Qb6S Qj8 QmV.
Import QaQ Qa5 Q4n.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qjb QddV.
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(YqF restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaE(YhI restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Import QbV QPx QNG QaJ1.
Local Definition epi_members:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_frame_epilogue)).
Local Example epi_scope:
List.forallb(YaE Yatj(Ydv epi_members))(functions guestAst)=true /\
List.forallb(YaE(fun _=>false)(Ydv epi_members))(functions guestAst)=true /\
excludes_site(fun _=>false)(Ydv epi_members)(Yh guestFn_frame_epilogue)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epilogue_restores(start head pre en:T):
YcOy start ->reached QG.entry_call start driver head ->
QbE.driver_prefix head pre ->Yal Yap pre=true ->2<=clock pre ->
mapped en ->Yl en=Yl(dec_clock pre) ->
Ycj(Yh guestFn_frame_epilogue)en(Yh guestFn_state_restore)YRm.
Proof.
intros Dirty Begin Prefix On Late M Eq x r t k Path Mx.
destruct(Ygb _ _ _ unique_restore_decl restore_parents(Yh guestFn_frame_epilogue)en x _(proj1 M)
ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)
as(p & u & At & Edge & [Bad|(f & args & ls & rt & Fn & Here & Call & ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yatj p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct epi_scope as(A & C & B).
pose proof(YOv _ _ _ _ _ _ A C B(proj1 M)At Mark)as Lex.
destruct(YfUu en u p _ args Lex Here)as(-> & _ & -> & flag & Ev & Nz).
destruct(YfUv en _ ls rt(proj1 M)Call)as(w & Snap & _ & Hw & Entry).
exact(choose_epilogue start head pre en _ flag w Dirty Begin Prefix On Late M Eq Entry Ev Nz Snap Hw r t k).
Qed.
End QdS4.

Module QddW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qep Qb6T.
Definition YfGm(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual _ _) (Call _ f _)_)_=>bool_decide(f=strlit "state_restore")|_=>false end.
Example concrete_epi_calls:YAm YfGm Yl2(YaCu(strlit "frame_epilogue")) /\
excludes_site(YhI YfGm Yl2)(fun _=>true)QG.entry_call=true /\YWL(strlit "frame_epilogue")=[Qep.epilogue_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YfUs {F}(start fin:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn_frame_epilogue)fin ->
exists head pre site,reached QG.entry_call start driver head /\driver_prefix head pre /\Yal Yap pre=true /\
follows_route Yerd YU(dec_clock pre)Qep.epilogue_call site /\child_run Qep.epilogue_call site(Yh guestFn_frame_epilogue)fin /\Yl fin=Yl site.
Proof.
intros C At;destruct concrete_epi_calls as((D & P) & Initial & Only).
destruct(Ygb _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p & site & Visit & Edge & [Bad|(fn & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YaCu in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "frame_epilogue")p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc9(invokes_name(strlit "frame_epilogue"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YWL(strlit "frame_epilogue")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(Ye9 _ _ _ _ start site epi_route C Visit)as(iter & Hit & Follow).
destruct(YFV start iter C Hit)as(head & pre & Begin & Prefix & On & ->).
exists head,pre,site;auto 9.
Qed.
End QddW.

Module Qaa9.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab QaN QddS QdS3.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Import QaGK QaVd Qkr Qcr QaP QaJ Q9B QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Import QKE Qbop QbQR QbVp Q88 QbZ.
Import QcQg Q4n QcQh.
Import Qb5Z QaYg QmV Qlo.
Import QddV QdS4 Qceh QddW Qb6T QbH Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_epi:YyE(Yh guestFn_frame_epilogue) (Yh guestFn_state_restore)YRm.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yfpj Ydh)).
intros input ctxt s0 k(Dirty & Facts) (result & last & Top & _ & Ztime)en Here.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
set(start:=set_clock k s0)in *.
pose proof(proj1 M:code start=Yi)as C.
destruct(YfUs start en C Here)as(head & pre & site & Begin & Prefix & On & Follow & Edge & Eq).
pose proof(Yd3 _ _ _ _ _ Follow)as V.
assert(Ci:code(dec_clock pre)=Yi).
{ pose proof(YN _ _ C _ _ Begin)as Ch.
exact(YN _ _ Ch _ _(Qc6.Ycf head pre Prefix)). }
pose proof(YfUr _ _ Ci Follow)as Frame.
destruct(evaluate(Yh guestFn_frame_epilogue,en))as[rr zz]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ Here Top E)as End.
pose proof(YaH _ _ _ _ V)as Hi.
pose proof(YA8 _ _ _ _ Edge)as Hi2.
assert(Late:2<=clock pre)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in Hi;lia).
exact(epilogue_restores start head pre en Dirty Begin Prefix On Late(path_mapped _ _ _ _ M Here) (eq_trans Eq Frame)).
Qed.
Theorem undo_inside_rounds:YyE YU(Yh guestFn_state_restore)YRm.
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ undo_inside_finish undo_inside_epi))).
intros input ctxt s0 k(Facts & F & E)s At en r t j Inside.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(YgYU s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(b & u & [-> | -> ] & Hit & Call).
- exact(F u(Yn _ _ _ _ _ _ At Hit)en r t j Call).
- exact(E u(Yn _ _ _ _ _ _ At Hit)en r t j Call).
Qed.
End Qaa9.

Module Qaba.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QzL Qkr QbL0 QG9.
Import Q87 Q88.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7.
Import QaaW Q4n.
Open Scope N_scope.
Definition restore_given:=List.app new_given[(strlit "state_restore",YRm)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yeg restore_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yg1(exit_cost(Yeg restore_given))revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)restore_given ->
Ych round_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.
End Qaba.

Module Qaek.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import QaaI.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Ych witness_rate root start p n ->
Ych lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yfq witness_rate root start(QnC.Ydb Yh9) ->
List.Forall(Yfc lean_rate root start)YV3.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 Y5b(YV3++Yatt lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)R ->
YID lean_rate m R split_all=Some n ->
Ych lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ(YYi lean_rate m R)split_all n a C Ia)as(j & Q & Le).
unfold YYi in Q.
destruct(walk_ok lean_rate _ Yii R root start A
(Yot root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yeg Yrg in YID lean_rate m(split_rows m)split_all.

 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Yeg gs in YID lean_rate m(split_rows m)split_all=Some q) ->
List.Forall(Ycg root start)gs ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Ych lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _(YmZ _ _ _ G)_ Check).
unfold split_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YbwQ _ _ _ _ G)].
Qed.
Definition exit_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 YacJ[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yii(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.

Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->YGj lean_rate YU revert_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Given(YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k((G & Site & Union) & E & Logs & Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,mark_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ Yrg mark_flat mark_checked Gm B). }

pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+(mark_select+5))eq_refl _).
refine(Yaq8 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
End Qaek.

Module QbBw.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
 
 
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark Yqe=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaE pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s Yqe e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ys8 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(YkV name,s)=(None,t) ->False.
Proof.
unfold YkV;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(YkV name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(YkV name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold YkV in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(YXA _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yg5 _ _ _ _ _ _ L Here Free).
- unfold Ycv6 in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(YXA _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yg5 _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ Ya7k=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match Yqe with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached Yqe s Yqe e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
destruct Yqe eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNp s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNp s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ Ya7k route_free _ _ _ _ L Here)as ->.
assert(b=Yqe)as -> by(rewrite(Qcr.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QbBw.

Module Qbfm.
Import QZj QaFJ Qv1 QdM QNS.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU.
Import QGb.
Import Qbv Qao Qa4W QE1 Qca Qa1 Qdu Qbh QgS QaP Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QJ QJp QJY Qd7 Qc5 Q50 Qwy QQU Qlk.
Import Base Classical.
Import Qax Qwy Qlk QMg QSn QnK QQV Qd7.
Import Qa3 Qao QaV Qbr QQ QN Qcz QY QaE QU Qac.
Import Qa4W QbiW.
Import QaK Qdu Qa1 Qca Qbx7.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
 
Lemma YghM {F}(a b:prog 64)(s:state 64 F):fst(evaluate(Seq a b,s))=None ->fst(evaluate(a,s))=None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u];[exact E|reflexivity].
Qed.
Theorem YcLW {F} f k(h x t:state 64 F)c args b ls rt:evaluate(YU,h)=(None,t) ->round_check f k=true ->code h=Yi ->
reached YU h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
exists pc,let s:=Ybj(Ya2 h)pc in
reached YU h Yz s /\fst(evaluate(Yz,s))=None /\eval h stop_test=Some(ValWord(n2w 0)) /\
eval s Yan=Some(ValWord(n2w k)) /\reached Yz s b(set_locals ls(dec_clock x)) /\
Yl(set_locals ls(dec_clock x))=Yl s.
Proof.
intros Run Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
assert(Dead:forall p,(match p with panLang.Assign _ _ _=>true|_=>false end)=true ->excludes_site(invokes f)no_dispatch p=true)by(intros[];try discriminate;reflexivity).
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0 & V0 & R0 & F0 & P0).
injection V0 as <-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1 & G1 & I1 & F1 & P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,F1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2 & _ & I2 & F2 & P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,F2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc & Pc & I3 & F3 & P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3 & _ & I4 & F4 & P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,F4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er & Er & I5 & F5 & P6).
injection Er as <-.
exists pc;cbv zeta.
change(reached Yz(Ybj(Ya2 h)pc)c x)in I5.
set(s:=Ybj(Ya2 h)pc)in *.
assert(Cs:code s=Yi)by exact C.
pose proof(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2(Yn _ _ _ _ _ _ P3(Yn _ _ _ _ _ _ P4(Yn _ _ _ _ _ _ P5 P6)))))as Site.
assert(Whole:fst(evaluate(Yz,s))=None).
{ change(fst(evaluate(Yz,s)))with(fst(evaluate(Yz,Ybj(Ya2 h)pc)));refine(eq_trans(eq_sym F5)_);refine(eq_trans(eq_sym F4)_);refine(eq_trans(eq_sym F3)_);refine(eq_trans(eq_sym F2)_);refine(eq_trans(eq_sym F1)_).
refine(YghM _ _ _ _);refine(eq_trans(eq_sym F0)_).
exact(f_equal fst Run). }
split;[exact Site|split;[exact Whole|split;[exact G1|]]].
assert(Nm:invokes f Yz=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0 & l0 & r0 & E0 & Hit & P7).
pose proof(Qcr.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yan)as[val|]eqn:Fetch;[|discriminate Args];injection Args as <-.
destruct(byte_word _ _ _ Fetch)as(w & ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk & Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(Yn _ _ _ _ _ _ P7(YbQ _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
Lemma YdYp {F}(s:state 64 F)ev n:YD s ev ->Yfv s n ->spendable s ev<n.
Proof.
intros Active(child & rec & chain & E & C & Spill & ->);unfold YD in Active;rewrite Active in E;injection E as <-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail & ->);unfold spendable;change(Ybh s ev 64+Ybh s ev 192<Ybh s ev 64+Ybh s ev 192+1+YgO s ev rec+Ygp s tail);lia.
Qed.
End Qbfm.

Module Qbvm.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I Qis QmQ QjV Qgi Qgl QhM QkJ QJV.
Import QXU Q3H QIH QPT QIA QY9 QcL Qyh QsD Q0k QPF.
Import QCB QcB QdC Qaw QHL Qjp Qia Qbh Q4m Qji Q5M.
Import QKe Q0b Q3Y Q6a QXL QuR Qt9.






Import QhR Qgl QkJ Q5y.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Theorem YbuF:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall head x,reached QG.entry_call start(Yh guestFn_run_frames)head ->QbE.driver_prefix head x ->Yal Yap x=true ->2<=clock x ->Yln x).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Yf7))).
intros input ctxt s0 k(D & Facts & Meter & _);cbv zeta;intros head x Hd Pre On Late.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(_ & Checked & _).
pose proof(YasJ input ctxt s0 k D Meter Checked)as Prem.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
exact(proj1(Above head Hd x Pre On ltac:(lia))).
Qed.
End Qbvm.

Module QbIv.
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
Import Qbw4 QtN QkI Qqi QY QT Qkw QRm QU QZ Q8G Qsy QO9 QaM QcQ MessageFields Qat Qri Qbq QoB QkT QJ Qac Qa8 QN Qj3 Qbl QeK QnL.
Import QRE Q8a.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

 
Lemma YdXE {F}(s:state 64 F)vs ls rt n:
Ya s(strlit "in_size")n ->
extra.OPT_MMAP(eval s)YaFH=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock s))(strlit "data_n")n.
Proof.
intros Arg Args Look.
cbn[YaFH List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
End QbIv.

Module Qcei.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import QbBw QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example YbGc:forallb(YaE run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct YbGc as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YNp)as -> by(rewrite(Qcr.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YkG entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YkG entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YkG entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcr.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qcei.

Module Qczy.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import QbBw QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qcei QOR QakG Qax5 QtL QZ4 QXv QeD.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YkG entry ->late_run lower YkG entry ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YxK entry child cr msg ->
reached YkG entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YkG,entry)))).
{ destruct(evaluate(YkG,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YYs input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YD en child)by(change(YD(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgE en child(cr+n2w 103)%w).
{ apply(YtZ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->YgE x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtZ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYA input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YbEY input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfJ z YkG entry /\reached YkG entry prologue p /\Yl p=Yl entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\YdS(w2n cr)(globals entry) /\YgE entry child(cr+n2w 103)%w /\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfJ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfJ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YkG)by(rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:YpE op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YFz op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybo op m 120)Open)as Length.
destruct(Ycnq op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybo op m 120)Length(Ybo op m 40)(Ybo op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybo op m 40);unfold Yj;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YD;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(YtZ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YfJ z ->late_run lower YfJ z ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok YfJ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeb z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch & Te & J).
assert(Pass:Yb1 z p bs tx msg fence first).
{ exact(YeA z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yds cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeb p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgF p entry);[intros Ow;apply YgR;exact(eq_sym Ep)|exact(YgF z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YD;rewrite <-Eg;exact Act)Fc ltac:(unfold Yj;rewrite <-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End Qczy.

Module Qczz.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX QbBw Qcei Qczy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qsy.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybm s c x ->YJ c(strlit "start_child")a ->
exists v,reached Ybm s message_site v /\lreach message_site v c x /\YAr call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(Yl1 _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 y0 y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yl1 _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YTe(snd Yw8))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N1)|].
destruct(YblD _ _ Guard)as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yw8)u)in Dr;rewrite S1 in L4,Dr.
destruct(Yl1 _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YDS=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybl key YDS Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YG ev ->
lreach message_site v c x ->YJ c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m /\Yj x m 40=panSem.Word g0 /\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qsy.child_msg_site,Ybm in L;rewrite YapU in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(YOX en t fp sp val(proj1 M)Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YcQT v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YdXE v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(Ycja en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmY en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfJ(YjA e) ->pairs_ok YfJ(YjA e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxl _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Ya9K e K))in Run;injection Run as <-.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybm g YfJ z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfJ z) ->
pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rv(YbQ _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjA e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjA e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjA e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply YLw;rewrite <-(proj2 Mx);exact Dm0. }
unfold YbK;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YaxE g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold Yay3;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm g ->late_run lower Ybm g ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Yds cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbN _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgF g z _ _ _ _ _ sender Pass Sender)(YgF g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qczz.

Module QczA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import Qb2c Qb8P Qbc5 Qc0f.
 
Lemma Ykfs cur d fee:
YSc((cur+d)/32)=YSc(cur/32)+fee ->cur mod 32=0 ->d mod 32=0 ->3*d<=32*fee.
Proof.
intros Price A B.
pose proof(N.div_mod cur 32 ltac:(discriminate))as C;rewrite A in C.
pose proof(N.div_mod d 32 ltac:(discriminate))as D;rewrite B in D.
set(w:=cur/32)in *;set(v:=d/32)in *.
replace((cur+d)/32)with(w+v)in Price by(rewrite C,D;replace(32*w+0+(32*v+0))with((w+v)*32)by lia;now rewrite N.div_mul by discriminate).
unfold YSc in Price.
pose proof(N.div_le_mono(w*w)((w+v)*(w+v))512 ltac:(discriminate)ltac:(nia)).
lia.
Qed.
Theorem YgdS {F}(s t:state 64 F)ev cur fee delta gas:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n fee<=gas ->gas<=200000000 ->3*w2n delta<=32*w2n fee.
Proof.
intros M Fr Ev Len Roof Al Run Paid Budget.
assert(Fin:fee<>Yjz)by(intro E;subst fee;change(w2n Yjz)with 18446744073709551615 in Paid;lia).
destruct(Ydkq _ _ _ _ _ _ _ M Run)as(f & x & m & u & Mm & Dm & Lm & Tail & X & AX & FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=Yjz))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved & q & Read & B & _).
assert(Em:YD m ev)by(unfold YD;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Yf3 32)=Some saved)in Read;rewrite(YeC m ev 32 cur Em(Yca m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaB store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbE entry v _ _ _ _(Ydy entry _ ev 32 Em)W First)))as Cell.
destruct(Ybi _ _ _ _ First)as(Lv & Gv).
assert(EvV:YD v ev)by(unfold YD;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(Ydkq _ _ _ _ _ _ _(YP _ entry _ _ First Mm)After)as(g & y & m2 & u2 & Mm2 & D2 & Lm2 & Rest2 & Y & AY & SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaB store _ _ _ _ eq_refl Rest2)as(fin & Second & Last)end.
pose proof(proj1(Ybi _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=Yjz))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yuw in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as <- <-.
assert(NZ:g<>Yjz)by(intro Eq;assert(T:bool_decide(g=Yjz)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>Yjz)by(intro Eq;assert(T:bool_decide(f=Yjz)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px & Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py & Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
rewrite Add in Py;rewrite Dsum,Fsum.
apply(Ykfs(w2n cur)(w2n x+w2n y)(w2n f+w2n g));[rewrite N.add_assoc,Py,Px;lia|exact Al|].
rewrite <-Dsum;exact Axy.
Qed.
End QczA.

Module Qb6U.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbKa QmJ QY QT QbF3 Qabx Qap QaE Qhw QbGN QaM QQ QacB QeT Qat QctX Qbc5 Qa77 QaQZ QJ Qac Qag Qob QN QeK.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YQq.
Import Qob QaQZ QcFJ QbX9 QahO QbON QciR QaP QczA QaM.
 
Theorem YgAB {F} cc(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=30000002 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate((YcD8 cc key tail),s)=(Some(panSem.Return rv),t) ->
exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(YiK i j k l) /\w2n(Yhb i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YcD8 cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YgM);(strlit "n1",YgM);(strlit "s2",YgM);(strlit "n2",YgM)],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a1 & b1 & c1 & d1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i1 & j1 & k1 & l1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ycw9 entry z value C Body)as(f & delta & -> & Limit).
pose proof(YciT entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaEU st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygzr cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin & Paid).

assert(Afford:w2n f<=30000002)by lia.
pose proof(YgdS entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YejS entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover & _).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
Theorem YgJY {F} (s t:state 64 F)ev gas cur key tail rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=30000002 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(YavX key tail,s)=(Some(panSem.Return rv),t) ->
exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(YiK i j k l) /\w2n(Yhb i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YavX key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YgM);(strlit "n1",YgM);(strlit "s2",YgM);(strlit "n2",YgM)],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a1 & b1 & c1 & d1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i1 & j1 & k1 & l1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ycw9 entry z value C Body)as(f & delta & -> & Limit).
pose proof(YciT entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaEU st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(YePd u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin & Paid).

assert(Afford:w2n f<=30000002)by lia.
pose proof(YgdS entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YejS entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover & _).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
 
Fixpoint swap(mark:prog 64->bool)(r p:prog 64):prog 64:=if mark p then r else match p with
| Dec k sh e b=>Dec k sh e(swap mark r b)
| Seq a b=>Seq a(swap mark r b)
| DecCall k sh f a q=>DecCall k sh f a(swap mark r q)
| _=>p end.
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Local Ltac decided:=match goal with |- context[bool_decide ?P]=>let H:=fresh in
assert(H:bool_decide P=true)by(apply bool_decide_spec;first[reflexivity|assumption|congruence]);rewrite H;clear H end.
Lemma Yj6F {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
exists z,evaluate(swap mark stop p,s)=(Some(panSem.Return(ValWord(n2w 0))),z).
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _(z & R)|a b s mid E A _(z & R)|k sh f args q s pc ls rt v mid E En Run Sv Sr _(z & R)].
- destruct target;cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;subst sh;decided;change(set_locals(locals s |+ (k,v))s)with(set_var k v s);rewrite R;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact R.
- cbn[swap];rewrite E;destruct En as(vs & Args & Look & Tick);eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,Run;repeat decided;cbn[andb];first[rewrite R;reflexivity|change(set_locals(locals s |+ (k,v))mid)with(set_var k v(set_locals(locals s)mid));rewrite R;reflexivity|match goal with |- ?G=>fail 1 G end].
Qed.
Lemma Yc1o {F} mark keys target(u:state 64 F)p s:caller_path mark target u p s ->
forall t,prefix_target mark keys p=Some t ->t=target /\YAr keys s u.
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _ IH|a b s mid E A _ IH|k sh f args q s pc ls rt v mid E En Run Sv Sr _ IH];intros t Q.
- destruct target;cbn[prefix_target]in Q;rewrite E in Q;injection Q as <-;split;try reflexivity;intros key _;reflexivity.
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> & Slots);split;[reflexivity|intros key I;rewrite(Slots key I);exact(unshadowed keys k s s v K key I)].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(_ && _)%bool eqn:C;[|discriminate Q];apply andb_true_iff in C as(_ & Fr).
destruct(IH _ Q)as(-> & Slots);split;[reflexivity|intros key I;rewrite(Slots key I)].
apply forallb_forall with(x:=key)in Fr;[exact(Ybl _ _ Fr _ _ _ A Logic.I)|exact I].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> & Slots);split;[reflexivity|intros key I;rewrite(Slots key I);eapply unshadowed;eassumption].
Qed.
End Qb6U.

Module QddX.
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
Import Qazp Qa8z Qbw3 QasW QbO8 QaHB QbO9 QY QT QU Qgw Qb8 Qga Qap Qgx QrS QaaC Qa0 QaM QQ Qbp Qab QaMl QoB QJ QkZ QajO Qaa QN QG Qbh QgS QPh Qj3 QQM.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qa9O.
 
Theorem YgJA(start a h site:S)op ev rec gas:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
YG ev ->w2n rec+104<=w2n ev ->
(forall x,caller_path YsJ(request_site(YME body))x body h ->
Ylv a ev rec x /\spendable x ev+2<=spendable a ev) ->
caller_path Yhe(Y2l body)site body h ->eval site YGp=Some(ValWord gas) ->
spendable site ev+w2n gas+2<=spendable a ev.
Proof.
intros body Kind M At Fr Gap Before Path Field.

assert(Cut:prefix_target(fun p=>Yhe p || YsJ p) []body=Some(request_site(YME body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & After).
destruct(Before x Early)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Visit))as Mx.
destruct(YdOz _ _ _ _(proj1 Mx)After)as(u & request & Walk & Step & Req & Same).
pose proof(Yn _ _ _ _ _ _ Visit Step)as Local.
pose proof(Yn _ _ _ _ _ _ At Local)as All.

pose proof(YGW a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(YdR3 u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)
as(rest & More & R & Vr & Debit).
assert(Shape:YK7 body=Seq(discard "extend_memory"[YZ8])(YapX op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y0Q _ _ _ _ _ _ More eq_refl)as(z & Call & Tail).
destruct(Ybrl start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz & Vz & Drop).
destruct(Yduw op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack & Obs) & _) & Len) & Final).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybh,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End QddX.

Module QddY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QaC Qln.
Import Qr1 QzH QjN QkI Qqi Qkb Qau QBF QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qaj0 QaaD Qamf Ql0 Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QaK Qa1 Qca Qcc Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp Qi8 Qd9 Qxi QEC QMK Q3R.
Import QN3 QZ QbA Qh1 Qj6 Qam QhF QdX QlK Qaq6 Qbv Qbe Qag QEi Qcf Qp1 Qer QbnC Qxl QeL Qbu Qga QcK QeT QmJ Qob QaQZ Qy8 QTA QaHB QjK Qa8z Qci QLx Qxu Qazp QciS QciR QbON QahO QaM QbQ Qaw Qbh QgS Qkg QDc QPH QczA Qb6U.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YiVA {F}(s:state 64 F)args vs p ls rt:
List.nth_error args 9=Some(Var Local(strlit "isz")) ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists size,Ya s(strlit "isz")size /\FLOOKUP ls(strlit "in_size")=Some(ValWord size).
Proof.
intros First Eval L.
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
destruct v9 as[[size]| |];try discriminate ty9.
destruct(QdP.mmap_nth _ _ _ _ _ Eval First)as(rv & [= <-] & Arg).
exists size;split;[exact Arg|reflexivity].
Qed.
Local Abbreviation generic_only:=(YpU[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Lemma YkX7 k sh src b(e:S)q x i j m n:FLOOKUP(locals e)src=Some(YiK i j m n) ->code e=Yi ->lreach(DecCall k sh(strlit "sat_word")[Var Local src]b)e q x ->generic_only q=true ->
exists u,lreach b u q x /\FLOOKUP(locals u)k=Some(ValWord(Yhb i j m n)) /\Yx u=Yx e /\code u=Yi /\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Val Ce L Q;destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & _)|(body & ls & rt & val & z & En & Run & _ & _ & Next)].
- vm_compute in Q;discriminate Q.
- destruct(YAp _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz & Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
assert(Out:val=ValWord(Yhb i j m n)).
{ pose proof En as(vs & Args & Look & _);rewrite Ce in Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Val in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
refine(Yalb _ z i j m n val _ Run);reflexivity. }
eexists;split;[exact Next|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[now rewrite Out|contradiction]|]].
split;[unfold Yx;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Definition call_op op:=op=241 \/op=242 \/op=244 \/op=250.
Definition is_mark(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "is")|_=>false end.
Definition Ygz6 op:=((op=?241)||(op=?242))%bool.
Definition Ya9I op:=if Ygz6 op then YbU else is_mark.
Definition Yc3w op:=if Ygz6 op then paid_quote op else YavX(Ygx op)(after_access(Yh(Yaz op))).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Definition size_tail op:=swap(Ya9I op)stop(after_access(Yh(Yaz op))).
Definition YeVj f:=arithmetic_reader 5 f ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Definition YkoO:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "op_mcopy";strlit "op_call";strlit "op_callcode";strlit "op_delegatecall";strlit "op_staticcall"].
Definition YeVk f:=negb(in_list YkoO f).
Definition YkoH op:bool:=
Yj7 YqI(effect_function Yae0 5)(before_mark Yb1T(Yh(Yaz op)))
&& reached_prefix_check Yb1T YeVk(arithmetic_read_only(arithmetic_reader 5))YeVj(Yh(Yaz op)).
Example quote_paths op:call_op op ->let body:=Yh(Yaz op)in
prefix_target(fun p=>Ya9I op p||Yb1T p)[]body=Some(Yc3w op) /\Ya9I op(Yc3w op)=false /\
(match prefix_target(Ya9I op)[strlit "in_size"](Yc3w op)with Some _=>true|None=>false end)=true /\YkoH op=true.
Proof. intros[->|[->|[->| ->]]];vm_compute;repeat split;reflexivity. Qed.

Definition Yc9M(p:prog 64):list(exp 64):=match p with panLang.Call _ _ a=>a|DecCall _ _ _ a _=>a|_=>[]end.
Definition Yggd(p:prog 64):Prop:=p=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(Yc9M p) \/
(p=DecCall(strlit "started")(dc_sh p)(strlit "generic_call")(Yc9M p)(dc_q p) /\hasc(strlit "generic_call")(dc_q p)=false).
Definition Yca4(pay:prog 64):Prop:=
pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")[Var Local(strlit "in_size")](dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
Yggd(dc_q(dc_q(dc_q(dc_q pay)))) /\
List.nth_error(Yc9M(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YGp /\List.nth_error(Yc9M(dc_q(dc_q(dc_q(dc_q pay)))))9=Some(Var Local(strlit "isz")).
Lemma Yjof p(e:S)c x args:Yggd p ->lreach p e c x ->YJ c(strlit "generic_call")args ->x=e /\args=Yc9M p.
Proof.
intros[E|(E & N)]L Here.
- rewrite E in L;pose proof(fun H=>lone_call _ _ _ _ _ _ H L)as Lone;destruct(Lone Logic.I)as(-> & ->).
cbn[YJ]in Here;split;[reflexivity|destruct Here as(_ & Eq);first[exact Eq|exact(eq_sym Eq)]].
- rewrite E in L;destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
+ cbn[YJ]in Here;split;[reflexivity|destruct Here as(_ & Eq);first[exact Eq|exact(eq_sym Eq)]].
+ exfalso;exact(Yg5 _ _ _ _ _ _ Tail Here N).
Qed.
Lemma YdLn pay(v:S)c x args b ls rt i j m n:Yca4 pay ->code v=Yi ->FLOOKUP(locals v)(strlit "in_size")=Some(YiK i j m n) ->
lreach pay v c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
exists gas,eval v YGp=Some(ValWord gas) /\eval x YGp=Some(ValWord gas) /\
Ya(set_locals ls(dec_clock x))(strlit "gas")gas /\Ya(set_locals ls(dec_clock x))(strlit "in_size")(Yhb i j m n).
Proof.
intros(E1 & E2 & E3 & E4 & E5 & A0 & A9)C Size L Here Entry.
pose proof(Yxl[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1 & L1 & M1 & C1 & Slots1).
assert(Size1:FLOOKUP(locals e1)(strlit "in_size")=Some(YiK i j m n))by(rewrite Slots1 by discriminate;exact Size).
rewrite E2 in L1;destruct(YkX7 _ _ _ _ _ _ _ _ _ _ _ Size1 C1 L1 Q)as(e2 & L2 & Isz & M2 & C2 & Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3 & L3 & M3 & C3 & Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4 & L4 & M4 & C4 & Slots4).
destruct(Yjof _ _ _ _ _ E5 L4 Here)as(-> & ->).
pose proof Entry as(vs & Eval & Look & _);rewrite C4 in Look.
destruct(YcnW _ _ _ _ _ _ A0 Eval Look)as(gas & Fwd & Gas).
destruct(YiVA _ _ _ _ _ _ A9 Eval Look)as(size & Isz4 & Len).
unfold Ya in Isz4;rewrite Slots4,Slots3,Isz in Isz4 by discriminate;injection Isz4 as <-.
exists gas;split;[|split;[exact Fwd|split;[exact Gas|exact Len]]].
unfold YGp in Fwd |- *;cbn[eval]in Fwd |- *;rewrite Slots4,Slots3,Slots2,Slots1 in Fwd by discriminate;exact Fwd.
Qed.
Definition Yc3t op:=match prefix_target is_mark[](Yh(Yaz op))with Some p=>p|None=>panLang.Skip end.
Example size_cut_check:Yca4 Yum /\Yca4 cc_pay /\Yca4(Yc3t 244) /\Yca4(Yc3t 250).
Proof. vm_compute;repeat split;first[left;reflexivity|right;split;reflexivity|reflexivity]. Qed.
Example quiet_cut_check op:op=244 \/op=250 ->prefix_target is_mark[](Yh(Yaz op))=Some(Yc3t op) /\
free(before_mark is_mark(Yh(Yaz op)))=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Lemma YdXG op(h:S)c x args:call_op op ->lreach(Yh(Yaz op))h c x ->YJ c(strlit "generic_call")args ->
exists pay v tgt,caller_path(Ya9I op)tgt v(Yh(Yaz op))h /\lreach pay v c x /\Yca4 pay.
Proof.
intros Op L Here.
pose proof(Yxl[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Kind:(op=241 \/op=242) \/(op=244 \/op=250))by(unfold call_op in Op;tauto).
destruct Kind as[Paid|Quiet].
- destruct paid_cut as(T1 & T2 & F1 & F2 & S1 & S2 & A1 & A2 & R1 & R2).
assert(Sh:exists tgt pay,prefix_target YbU[](Yh(Yaz op))=Some tgt /\free(before_mark YbU(Yh(Yaz op)))=true /\
tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true /\free(rest tgt)=true /\Yca4 pay).
{ destruct Paid as[->| ->];[exists YQb,Yum|exists YQc,cc_pay];repeat(split;[assumption|]);apply size_cut_check. }
destruct Sh as(tgt & pay & T & F & E & A & R & Pay).
destruct(cut_state generic_only YbU(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)
as(v & pre & Lv & Path & Rv & Run & Same).
exists pay,v,tgt;split;[replace(Ya9I op)with YbU by(destruct Paid as[->| ->];reflexivity);exact Path|split;[|exact Pay]].
rewrite E in Lv;destruct(Yew _ _ _ _ _ Lv)as[(-> & _)|[In|(z & _ & In)]].
+ contradiction Here.
+ destruct(YFo _ _ _ _ _ _ In)as[(-> & _)|(w & _ & In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
+ exfalso;exact(free_out _ _ _ _ R In Q).
- destruct(quiet_cut_check op Quiet)as(T & F).
destruct(cut_state generic_only is_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)_ _ h c x T F Q L)
as(v & pre & Lv & Path & _).
exists(Yc3t op),v,(Yc3t op);split;[replace(Ya9I op)with is_mark by(destruct Quiet as[->| ->];reflexivity);exact Path|split;[exact Lv|]].
destruct Quiet as[->| ->];apply size_cut_check.
Qed.
Example quote_closed:forallb(YaE Yb1T YeVk)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkoJ op(h x:S)q ev rec:call_op op ->mapped h ->YG ev ->Ya0 h ev rec ->
reached(Yh(Yaz op))h q x ->Yb1T q=true ->spendable x ev=spendable h ev.
Proof.
intros Op M Fr St At Mark.
destruct(quote_paths op Op)as(_ & _ & _ & Chk);apply andb_true_iff in Chk as(_ & Prefix).
refine(proj2(reached_prefix_sound Yb1T YeVk(arithmetic_read_only(arithmetic_reader 5))YeVj(Yh(Yaz op))h
(fun s=>Ya0 s ev rec /\spendable s ev=spendable h ev)_ _ _ quote_closed _ Prefix h q x(proj1 M)(reached_root _ _)(conj St eq_refl)At Mark)).
- intros s t Same(S1 & S2);split;[exact(YhF s t ev rec Same S1)|].
rewrite <-S2;unfold spendable,Ybh,Yj;now rewrite(f_equal fst Same:memory t=memory s).
- intros p Pure u r t Now(S1 & S2)Run _.
pose proof(Ydf _(@YbP _ 5)p Pure u t r(YN _ _(proj1 M)_ _ Now)Run)as Same.
split;[exact(YhF u t ev rec Same S1)|].
rewrite <-S2;unfold spendable,Ybh,Yj;now rewrite(f_equal fst Same:memory t=memory u).
- intros p f args Ok Called.
unfold YeVj in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|Pop]|Mask].
+ intros u b ls rt r t Now(S1 & S2)Enter Run Flow.
destruct(YAp _ _ _ _ _ _ _ _ Pure(YN _ _(proj1 M)_ _ Now)Enter Run)as(Mz & Gz).
assert(Same:Yx t=Yx u)by(unfold Yx;now rewrite Mz,Gz).
split;[exact(YhF u t ev rec Same S1)|].
rewrite <-S2;unfold spendable,Ybh,Yj;now rewrite Mz.
+ refine(YbKw _ h ev rec _ M Fr p f args _ Called).
apply bool_decide_spec in Pop;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Mask;subst f;intros u b ls rt r t Now(S1 & S2)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Now)as Mu.
pose proof Enter as(vs & _ & Found & _);assert(Lg:=Found);rewrite(proj1 Mu)in Lg.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs b ls rt Lg(set_locals ls(dec_clock u))t ex(proj1 Mu)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Found)as ->.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
pose proof S1 as(Ev & Cur & Em & Pl).
destruct(Ywr(set_locals ls(dec_clock u))t ev v(proj1 Mu)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(Gl & Mem).
change(globals t=globals u)in Gl.
assert(Low:forall i,i+8<=240 ->Yj t ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite <-S2;unfold spendable,Ybh;rewrite !Low by lia;reflexivity].
split;[unfold YD;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybd;rewrite Gl;exact Em|]]].
destruct Pl as(base & sp & cap & fp & top & B8 & B16 & B232 & Rest);exists base,sp,cap,fp,top;rewrite !Low,Gl by lia;exact(conj B8(conj B16(conj B232 Rest))).
Qed.
 
Theorem YdXA op(o h v:S)tgt ev rec:call_op op ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
Ylv o ev rec h ->spendable h ev<=30000002 ->caller_path(Ya9I op)tgt v(Yh(Yaz op))h ->
exists i j m n,FLOOKUP(locals v)(strlit "in_size")=Some(YiK i j m n) /\w2n(Yhb i j m n)<=2^32.
Proof.
intros Op M Fr Gap View Gas Path.
destruct(quote_paths op Op)as(Cut & Off & Keep & Chk).
apply andb_true_iff in Chk as(ChkV & _).
destruct(YSF _ _ _ _ _ _ _ Path Cut Off)as(x & Early & After).
destruct(YfW _ _ _ _ _ Early)as(pre & Run & Same).
pose proof(YapP _ _ _ o ev rec _ ChkV M Fr Gap View Run Logic.I)as Vp.
assert(Mark:Yb1T(Yc3w op)=true)by(destruct Op as[->|[->|[->| ->]]];reflexivity).
pose proof(YkoJ op h x _ ev rec Op M Fr(proj1(proj1(proj1(proj1 View))))(cut_path_reaches _ _ _ _ _ Early)Mark)as Dx0.
pose proof(YGW o pre x ev rec(eq_sym Same)Vp)as Vx.
assert(Dx:spendable x ev<=30000002)by lia.
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
destruct Vx as(((Stack & _) & Buf & Ar) & (cur & Len & Al)).
pose proof(proj1(proj1 Stack))as Ev.
pose proof(Ybo x ev 64)as Gx.
assert(Bound:w2n(Y8(memory x)ev 64)<=30000002)by(unfold spendable,Ybh in Dx;rewrite Gx in Dx;cbn[theWord]in Dx;lia).
assert(Roof:w2n cur<=scratchEnd).
{ destruct Buf as(fp & Fp & Base & Cap & Below);destruct Ar as(hp & fp1 & sp & (_ & Fp1 & _) & (_ & _ & _ & Fs & Top & _)).
rewrite Fp in Fp1;injection Fp1 as <-.
rewrite Ybo in Len;injection Len as Len;rewrite Len in Cap;lia. }
destruct(Yj6F _ _ _ _ _ After)as(z & Ret).
assert(Size:exists i j m n,FLOOKUP(locals x)(strlit "in_size")=Some(YiK i j m n) /\w2n(Yhb i j m n)<=2^32).
{ destruct Op as[->|[->|[->| ->]]].
- exact(YgAB false x z ev _ cur(Ygx 241)(size_tail 241)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YgAB true x z ev _ cur(Ygx 242)(size_tail 242)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YgJY x z ev _ cur(Ygx 244)(size_tail 244)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YgJY x z ev _ cur(Ygx 250)(size_tail 250)_ Mx Fr Ev Gx Bound Len Roof Al Ret). }
destruct Size as(i & j & m & n & Size & Fit).
destruct(prefix_target(Ya9I op)[strlit "in_size"](Yc3w op))as[t|]eqn:K;[|discriminate Keep].
destruct(Yc1o _ _ _ _ _ _ After t K)as(_ & Slots).
exists i,j,m,n;split;[rewrite(Slots(strlit "in_size")(or_introl eq_refl));exact Size|exact Fit].
Qed.
End QddY.

Module QcQi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QaC Qln.
Import Qr1 QzH QjN QkI Qqi Qkb Qau QBF QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qaj0 QaaD Qamf Ql0 Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QaK Qa1 Qca Qcc Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp Qi8 Qd9 Qxi QEC QMK Q3R.
Import QN3 QZ QbA Qh1 Qj6 Qam QhF QdX QlK Qaq6 Qbv Qbe Qag QEi Qcf Qp1 Qer QbnC Qxl QeL Qbu Qga QcK QeT QmJ Qob QaQZ Qy8 QTA QaHB QjK Qa8z Qci QLx Qxu Qazp QciS QciR QbON QahO QaM QbQ Qaw Qbh QgS Qkg QDc QPH QczA Qb6U.
Open Scope N_scope.
Import ListNotations.
Import Qazp QyJ QrZ QcK1 QaX8 QkZ QPh QbdG Qa7l QaZb QbgS QaHB Qa9O Q8b QddX QddY.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas /\Ya g(strlit "in_size")size /\w2n size<=2^32 /\w2n gas<=200000000.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->Yaw s ev rec ->Yab s ev ->Y7 s ->Ydp s ev ->Ylv s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YGW s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybh,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
Yl h=Yl s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->Ydp s ev ->
spendable s ev<=30000002 ->YarQ h(Yaz op)ev rec ->
(forall o node a0,YJ node(strlit "get_account")a0 ->Y4O(Yey op)h o ev rec node(strlit "get_account")a0) ->
lreach(Yh(Yaz op))h c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YdXG op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YdXA op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(YdLn pay v c x args b ls rt i j m n Shape(YN _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & Fv & _ & Gas & Len).
assert(Path':caller_path YbU tgt v(Yh(Yaz op))h).
{ replace YbU with(Ya9I op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Ycrf s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_ & a0 & b0 & c0 & d0 & gas' & _ & Fv' & Paid).
rewrite Fv in Fv';injection Fv' as <-.
exists(Yhb i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
mapped s ->Yl h=Yl s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->Ydp s ev ->
spendable s ev<=30000002 ->Yawy h(Yaz op)ev rec ->
lreach(Yh(Yaz op))h c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YdXG op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YdXA op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(YdLn pay v c x args b ls rt i j m n Shape(YN _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & _ & Fx & Gas & Len).
assert(Start:caller_path Yhe(Y2l(Yh(Yaz op)))x(Yh(Yaz op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d & ->).
destruct(YaJE d)as(Cut & N1 & Free & _).
destruct(cut_state(YpU[strlit "generic_call"])Yhe ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yaz(quiet_op d)))_ h c x Cut Free
(Yxl[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w & pre & In & Cp & _).
destruct(Yhi _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
- destruct d;exact Cp.
- exfalso;exact(Yg5 _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path YsJ(request_site(YME(Yh(Yaz op))))y(Yh(Yaz op))h ->Ylv s ev rec y /\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YbJk s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V & P);split;[exact V|lia]. }
pose proof(YgJA start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(Yhb i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QcQi.

Module QddZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qbv Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QTA QaC Qln.
Import Qci Qr1 QzH QjN Qkg QkI Qqi Qkb Qau QBF QaM QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qxl Qaj0 QaaD Qamf Ql0 Qbu Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp QjK Qi8 Qd9 Qbe Qxi QDc QEC QMK Q3R.
Open Scope N_scope.
Import ListNotations.
Import Q9Z Qa92 QaZb Qazp QyJ Qga QgS QPH QbBw QcQi.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh(Yaz op))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let builder:=BuilderKeyBuffer buf in
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEo s tx ->
Ydp s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok Ybm g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YZ1 cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Ya1d input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YagZ o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbU(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yei s h1 ev rec MG1 Ex)Before After
(Yej s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yaid s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(Ya69 input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(YaX5 cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(Ybjs input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.

assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYh h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbN _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(Yei pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YzH cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QddZ.

Module QdS5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z QbBw Qczz QddZ.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached Yz s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(YaSn s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnT s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaJ _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdS5.

Module QbEV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qdu Qbi Qdc Qat QkG QdW Qaf Qao QJ QbG QN.

Import extra.
Import Q9X QbCw QJw QkT.
 
Open Scope N_scope.

Local Definition emit_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdc.callees YjT).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_emit_away_from_transfer_branch:
forallb(YaE emit_site dispatch_name)(functions guestAst)=true /\
excludes_site emit_site dispatch_name YjT=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yug with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
Yug=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.


Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
eval(YBV en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YBV en msg).
pose proof(Ybc s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YNt s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem YlUw {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
reached prologue en site caller ->YJ site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:emit_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(YaT emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(YUX en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ya7 _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=YBV en msg)in *.
destruct(Ya5 _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaT emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT emit_site dispatch_name Closed YjT at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
Lemma zero_test_entry {F}(s:state 64 F)body ls rt:
code s=Yi ->
QJ.entry_call(set_var(strlit "v")YIc s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=Yh guestFn_u256_is_zero /\FLOOKUP ls(strlit "a")=Some YIc.
Proof.
intros C(vs & Args & Lookup & _).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YIc s))[Var Local(strlit "v")]=Some[YIc]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _;split;reflexivity|discriminate Lookup].
Qed.

Lemma YlT4 {F}(s caller:state 64 F)site:
code s=Yi ->eval s YaLD=Some YIc ->
reached guarded_transfer s site caller ->emit_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_emit_away_from_transfer_branch as(Closed & _).
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])YaLD
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s YaLD=Some _|-_=>rewrite V in Eq;injection Eq as <- end.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(p & u & Edge & Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer Yug prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & _)end.
pose proof(YaT emit_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YIc s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>
rewrite(Yfk3 st Arg)in E;injection E as <- <- end.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(p' & u' & Branch & Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as <-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(YaT emit_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem Yc3q {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->YiL en msg ->
reached prologue en site caller ->YJ site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag & Field & [->|Value]).
{ exact(YlUw en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:emit_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(YaT emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(YUX en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ya7 _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=YBV en msg)in *.
destruct(Ya5 _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s YaLD=Some YIc).
{ unfold YaLD;cbn[eval];rewrite(Ybc s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+ exact(YlT4 s caller site Code V After Move).
+ pose proof(YaT emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT emit_site dispatch_name Closed YjT at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QbEV.

Module QdS6.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbEV Qczz QbIv QbjV Qbw4 Qbyt QN3 QLX QbBw Qcei Qczy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiL en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YasI en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yc3q en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->YiL z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag & Flag & Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YaHl p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YlW g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdS6.

Module QdS7.
Import byte.
Import QjY QTC QS3 Qiw QQS QHw QQi Qis Qqw Qd1.
Import Qbr Qbe QJn QJu QTX QNR Qht Qzu Qb4.
Import Qa6 Qc8 Qd7 QB0 Qs2 QS4 Qaq Qby Qnt QSL.
Import QMg QU2 QSG QQV QcW QiP QgB QoL QiX.
Import Qj4 QxG QyW QVc Qbo QSu QS8 QSv QVv QMx.
Import Quw QbF QC6 QTf QIs QWM Qof QWN QWO.
Import QWC QWP QaT Qwy QQU QSn Qbs QXq QV3.
Import QyV QNS Qmh Qa2 Qmn Qao QaJ QaF Qsh Qw4 QE0.
Import QIQ QX8 Q8a Qqi Qkw QRm Q8G Qsy QcQ MessageFields.
Import Qat Qa8 QeK Qa7 Qpu Qgb Qa0 QPY QzY QVd QEr.
Import QWL QSX QRK QFO QeH Qke QU1 QMa QKT QUV QXR QAZ.
Import Qvz Qnl Qj9 QFb QIz QbN QYg Qvj QYp QYU QYq QYr QXh.
Import Qn9 Ql4 QaP QkI QtN Qi8 QsY Qqs Qri QKj QxT.
Import QBe Qgg Qks Qov QRE QQG QoB Qaap QbP Qiq QTI.
Import QdK Qf9 QNg QTa QaM Qbu QbV QfI Qbw Qgk QaX.
Import QuE QbA QeT QPh QJw Qhw QO9 QnL Qv1 QhC QyJ QST.
Import QR1 Qkg Qbg Qgx Qte QVW Qxi QKD QUe QmP.
Import Qj3 Qbl Qjh.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE Qr2 Quj Qfq QoU Qkv Qsl Qy1 Qsv QAa Qzt.
Import Qzs QyK Qzw QIf Qmz QqV Qk4 QEk Qzj.
Import QgD QeR QdY QJC Qy4 QmO Qul Qgp QoQ.
Import Qum Qxz QuQ Qw2 QuI QfR QaA Qcj Qh8.
Import QdI Qqr Qag Qv0 QwT QtU Qp8 QnF QsC QjU.
Import QiS Quk Qs3 Qw5 Qxr Qvw QkL Qlr Qlv Qih.
Import QvV Qur QtQ QtY Qxc Quh QaG.
Import Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qlc Qae Qap Qjz Qf7 Qxm QoJ QlI.
Import Qky Qa3 Qhn Qfm QaY Qex Qcz Qep QaC Qlo QbG QaZ.
Import Qld QbH QmL Qjy QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec QyB QyD QuU QDO QDA Qsa.
Import Qnb Qsm QAd QC2 QFZ QyC Qnh QyL QnE QvD.
Import Qmk QwV QwJ QwE QwG QBg QaN Qaz Qto.
Import Qvp Quy Qve QaD Qvo Qvt QuW Qug Qvi QqP Qvh.
Import Qvs QU Qbp Qbj QoI QcL Qc6 QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qad Qnq Qtv.
Import Qbf Qqd Qrs Qan QtP Qj2 QjJ Qho Qbh Qsr Qgf.
Import Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg Qpz QcX.
Import Qcn QcF Qbk Qba QaB Qnz QcM Qdo QaU.
Import QlJ Qgt Qvb Qk6 QhR Qux QY QT Qah Qb1 Qdd Qcr.
Import Qeh Qeq Qel Qj7 QZ QmT Qko QaE Qph Qtu.
Import QjD Qqp QtT QbK QaV QbZ QaQ Qo6.
Import QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG.
Import QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU.
Import Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK.
Import Qam Qav QkO Qgj Qmp Qkm QvT QdA Qau QuX Qwo Qk8.
Import Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC.
Import QuD Qgd QvQ Qq5 QpU.
Import Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7.
Import QyQ QyR QAl QEo Qy6 Qzk QyM Qps Qmm Qqb.
Import QvW QoW QpE QiF QCN QcB Qot QzK QjQ QmW.
Import Qpg Qax Qc5 Qs7 Qgi Qgl QhM QkJ QjV QdC Qij.
Import Qdu QrO Qcy QGb QE1 QI0 QGk QII QC8.
Import Qlk QnK QFc QdM QiD QvZ Qf3 QeD Qb9 Qas.
Import QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai.
Import QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX.
Import QnA QaR QN QG Qet QpW Qv7 Qaw QoC Qar QB7 Qeu.
Import Qng QmD QwI Qeg QdN Ql0 QaW QEC QXH QTA QkZ.
Import QjR Qce QG2 QkW Qb8 QDc QjK QGx QE2.

Import QN3 QLX.
Open Scope N_scope.
Import ListNotations.
Import Q8b QbBw QdS6 QcQi.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yei x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeK h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YaJE b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qcr.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YvP input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(YaYg(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(YdN(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:YlW g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(Yam9(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeD input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdS7.

Module QdS8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z QbBw Qczz QddZ.
Import QaK Qa91 Q8b QcQi QdS7.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->eval s Yan=Some(ValWord(n2w(quiet_op b))) ->
reached Yz s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yei x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(Ya7I input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdS8.

Module QczB.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.


Import QL6 Qid.
Import Qbyt.
 
Definition Yfos:=List.skipn 3 Ybie.
Example code_store_suffix:after_stores 10 YawQ=
Seq(Store(message_slot 104)(local_arg "code_address")) (write_fields Yfos YbXJ).
Proof. reflexivity. Qed.
Theorem YjGn {F} (s t:state 64 F)m parent gas bank n transfer ret:
Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->
Yake s gas bank ->Ya s(strlit "code_address")n ->
Ya s(strlit "transfer")transfer ->
evaluate(YawQ,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\Yj t m 104=panSem.Word n /\Yj t m 136=panSem.Word transfer.
Proof.
intros M P(Sc & G & B & V & tr & stat & dis & Tr & St & Dis)N Tr' E;unfold Ya in Tr';rewrite Tr in Tr';injection Tr' as <-.
destruct(Yg7P 10 _ _ _ _ E)as(u & Loc & Run).
rewrite code_store_suffix in Run;destruct(YcM _ _ _ _ _ _ Run)as(v & Store & More).
destruct(local_store_frame u v m(strlit "code_address")n 104 ltac:(unfold Ya;rewrite Loc;exact M)
ltac:(unfold Ya;rewrite Loc;exact N)Store)as(Lv & Cell & Other).
assert(Sv:scalar_inputs v)by(unfold scalar_inputs,Ya;rewrite Lv,Loc;exact Sc).
destruct(YbmW Yfos _ _ _ m ret ltac:(unfold Ya;rewrite Lv,Loc;exact M)
Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12)More)as(z & Lz & Keep & End).
assert(L:locals z=locals s)by congruence.
destruct(YdrC z t m parent tr stat dis ret)as(d & Old & Result & Depth & Flag & Last);
try solve[unfold Ya;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold Yj;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.

Theorem YdmQ {F} (s t:state 64 F)fp sp gas bank n transfer ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Yake s gas bank ->Ya s(strlit "code_address")n ->
Ya s(strlit "transfer")transfer ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\Yj t m 104=panSem.Word n /\Yj t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
destruct(YPI _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & V & Look & New & Fields & ->).
injection V as <-.
assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[code set_var set_locals]in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(Yb4d st u fp sp val C Sp Fp Order New)as(m & -> & _)end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(YjGn st z m parent gas bank n transfer ret eq_refl eq_refl
(YbWx s u parent m gas bank Args)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T)Fields)end.
Qed.
End QczB.

Module QdS9.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX QbBw Qcei Qczy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaN Qiq Qau Qf9 Qjv Qbu Qax QcL QXH QE3 Qke QAZ QEr QWL QDc QavG Qczz QczB.
 
Local Abbreviation creation_calls:=(YpU[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcN=Some Y22 /\
excludes_site(YpU[strlit "start_child"])(fun _=>true)(before_mark message_mark YcN)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaE message_mark YlE)(functions guestAst)=true /\
forallb(YaE message_mark Yjl)(functions guestAst)=true /\excludes_site message_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->
exists m,reached Yby g YcN m /\lreach YcN m c x.
Proof.
intros L Here.
pose proof(Yxl[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxl[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygs gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YaAt=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YaAt extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yby g0 ->lower<=clock x ->
lreach Yby g0 c x ->YJ c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m /\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(YpU[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcN _ g c x Cut Free
(Yxl[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y22 in Lv.
destruct(Yhi _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaH _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:Y7 v).
{ refine(YkX message_mark start v Y22 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmQ en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YTa in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdS9.

Module QdTa.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import QbBw QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qcei QU Qak QDc Qlk Qb6U QaM Qbu Q9X Qri QaP Qat.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yug YjT.
Definition ca_body:=match YjT with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YpU[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)after_msg) /\
YjT=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some YjT /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(YaE dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(Yg5 _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Yl1 _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(Ydy en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(Yxl[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg YjT s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(Yc1o _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v YjT(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Yl1 _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(Ybc v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(Yg5 _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yg5 _ _ _ _ _ _ In Here No).
Qed.
End QdTa.

Module QdTb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qak QaX.
Import QaHA Qks Qb8 QbPF QKj QxT Qag Qbs.
Import QbeY.

Import QIQ QSu QS8 QSv QVv QMx QeD Qb9 Quw QT Qah Qdd Qcr Qj7 Qan QbF Qbg QaE QbK QbZ QC6 Qaf QWM Qof QWN QWO QWC QWP Qiv Qw4 QdY Qad Qbl QaT.

Import QdM Qv1.
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX QIz Qaa QN QkW QG QQG Qaz Qaw QoC Ql0 Qar Qbn1.
Import Qa9I QbeF Qa3 Qi8 QjK Qax Qao QdW QsK QDc QavG QXh QcnW Qb6J QX8 Qb6K Qb6L Qb6M Qb6N Qcec Q1c Q5k Qlk QnK Qwy QNS Qc5 QE0 Qsh QV3.
Open Scope N_scope.
Import ListNotations.
Import QakG QawA QbBw Qcei Qczy QdTa.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->QJ.entry_call w(strlit "start_child")Yabv p ls rt ->
(exists m,Ya w(strlit "cm")m /\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Entry(mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yhr w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(YaEr w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=YjA en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:YarK s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ync w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb2 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxl _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(Yg5 _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YfX s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y5d en0 z).
{ apply YbpZ;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YfX,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YfX Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:YiE z(strlit "csnap"::Yfw)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ycpq input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ycj7 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ycwa bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(Ycj6 cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:Yds cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(Yn _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya4 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdTb.

Module QdTc.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qv1.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import Ql0 Qar.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM QoC Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi QDc Qaye QawA Qs7 Q1c Q5k Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Import QbZ QEC QbBw QdS9 QdTb Qau.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->Yl e=Yl a ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->Yjr a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Ye1 d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical[strlit "generic_create"](Ye1 d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qcr.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(Ycj5 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(Ycx6 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(YcjT cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdM a pre en bs tx Eq Spre))].
refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=Yabv)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdTc.

Module QdTd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Open Scope N_scope.
Import QbBw QdTc.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(Ye1 d)h ->Yl h=Yl s ->pairs_ok(Ye1 d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yjr s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(Yxf s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnT s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdTd.

Module Qazy.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qdu Qhn Qfm QbS Qcc.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qk5 QaK.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE QbQ Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 Qaj QuX QQ Qai Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import panSem.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC Qaj QQ.
Import Qij.
Import QaK Qdu Qa1 Qca QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Open Scope N_scope.
Import QII QnK.
Import QhR Qga QgS Qbh Qgx QGk QE1 QGx QrO Qa3 QN3 Qlk Q8b QE2 QC8 Qv7.
Import QamD QbkF Q6A QbBw Qbfm Qbvm QdS5 QdS8 QdTd.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YlS 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YD in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YdYp x ev credit Act Pot)as Low.
split;[apply(Yrs x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybh,Yj in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Ye1 d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds YuI)).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_alt_bn128_pairing_check"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Yxh(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart YU=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YlS 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YU h ->evaluate(YU,h)=(None,t) ->pairs_ok YU h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YlS 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ stopped_rounds All))).
intros input ctxt s0 r((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(YFV start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=Yi)by exact(Yny start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(Yw1(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YU h Yqe e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Yny h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YcLW f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->pairs_funded YU s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YaAr 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YWp 3 _ _ _ _ At)(YYp 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YWp 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qazy.

Module Qael.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QaaI.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Lemma pre_entry {F} root(start:state 64 F)n:
Ych lean_rate root start run_body n ->
Yfc lean_rate root start(Ykb n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QQE.run_decl)). subst body.
exact(P s R M H).
Qed.

Lemma funded_check:Yg1(Ynd[Ykb pre_new]lean_rate Yrg[84;85;240;245]YUT)YaHv=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Theorem done_rate:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)lean_rate YaHv).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ G(YaI _ _ YIk done_pairs_hold)));intros input ctxt s0 k(H & Site & Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))]. }
exact(proj2(YaKL YU s[Ykb pre_new]lean_rate Yrg[84;85;240;245]YUT YaHv
Gm(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _))
(YhP _ _ funded_check)s t j(reached_root _ _)M Heap E W)).
Qed.
End Qael.

Module QdTe.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.










Import QVY.






Import Qig Qah Qaf Qaa QF9.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qn2 Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.
Import QM8 QqJ.
Import QBG.
Import QdM.

Import QBr.

Import QZ.
Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW Qcg QbJ.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import Quz QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.
Import QKM Qlq.
Import QKL QSF QTL.
Import Qyn Qgp QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY Qi4.
Import Qy0.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QJ Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QfG QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q QQA Qdj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QWs QavE Qazv Qb5K Qcdi QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g QbAS QcmM.
Import Qag2 QaXh.

 
Import QpJ Qbaa QcPH Qdcy.
Theorem Yk1M input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>Ydz(Ydr arr)item p k \/Q p k in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
YFj item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydw,first_head)=(None,mid) ->
reached YbG b YbX mid ->
let High:=Ydz(Ydr arr)item in

Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len /\YRq arr buf tx packet msg c len) ->Yat Q item ->
(forall p k,seed p k ->forall c len,Q c len ->YS c len p k) ->
(forall c len,Q c len ->Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)) ->
Yj mid tx 32=Yj b tx 32 /\
exists h0 outer sources,Yia mid tx h0 outer sources /\
YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) /\
forall inner,reached YbX mid YgD inner ->lower<=clock inner ->
(exists X,YhU inner h0 sources X) /\Ykj mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(Ye8k input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)
as(Transport & StableB & SnapOuter & SepMid & _ & Link & Carry & Tx & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
destruct Use as(Above & SeedOf & Use);
pose proof(proj1 Use)as SrcUse;destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,Ydu sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k(r & J & W & Part);pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YbG b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof(Yd7 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)).
{ intros c len J;exact(Transport c len(YcIh bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydu sources)in *.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p /\w2n p+k<=w2n h0).
{ intros p k(r & J & W & Part);destruct(Rows r J W)as((Base0 & Key0 & Wide0 & Cont) & _).
pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(Ycu tailfin h0(Yv r) (Yas r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YQ4 mid bs tx msg fence first owns Q Src _ _).
- exact(Ya80 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yd8 mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdE mid dir(YpO Both)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
apply(YDw mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YaTL b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1 & Hi1).
exact(Ya2N b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
split;[exact(proj1(proj2(proj2 SnapOuter)))|].
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcA start))YaD=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YEF pl bo lo a).
{ intros a[E|(Top & Sp & Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YEF pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top & Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as <-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfx owns lo bs arr buf a).
{ intros a J;refine(Ya57 bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YF)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybz=Some(ValWord buf)).
{ rewrite(proj2(Yam _ _(proj1 builder_key_checks)YbG b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Yba start w).
{ intros w Now;rewrite Name in Now;injection Now as <-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r & Ir & Wd & Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_ & _ & (_ & Slot) & _ & _ & (top & Rd) & _).
pose proof Now as(_ & _ & (_ & Slot') & _ & _ & (top' & Rd') & _).
apply(Ya6 mid top' top actual item(YaO mid top' actual Rd')
(YaO mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_ & _ & _ & _ & _ & _ & _ & _ & TxF & FenceM & _).
refine(YcYF mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0 & Hi0 & Buf0 & Gap).
destruct J as[J|J].
+ pose proof(Gap p k(or_intror J))as G;unfold YS in *;tauto.
+ pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+ exact(proj2(Each p k J)).
+ pose proof(proj1(SrcSpan p k J));apply YcIf;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1 & _ & _ & RowsI & _) & _) & _ & Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End QdTe.

Module Qdd0.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.






Import QaT QaI.


Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QtB QrX Qvu QpJ QhO QcnE.
 
Import QdTe Qeu.
Theorem YfxW packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar sys ->reached Yar sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbO sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
YbvE packet sys out en b bs pl rows n bo arr) ->
YdZ start en bs arr ->
reached YbG b YbX z ->
exists tx msg fence first h0 outer sources,
(forall h,Yo sys h ->w2n h<=w2n tx) /\
w2n tx+72<=w2n(Yv outer) /\Yia z tx h0 outer sources /\
(exists owns,YZ z bs tx msg fence first owns /\forall p k,Ydu sources p k ->owns p k) /\
forall inner,reached YbX z YgD inner ->lower<=clock inner ->
(exists X,YhU inner h0 sources X) /\Ykj z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YF)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YR1 start en(proj1 M)R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(YaA0 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbR b hp ws item)by(change(YbR(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaH _ _ _ _ ToEn);pose proof(YaH _ _ _ _ Build);pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YaEL start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key Yayu ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YVd _ _ _ Code Route key J).
exact(YVd _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(YaC8 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir & DirFrame).
destruct(YaLC start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)Ybz=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)Ybz=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YaKI sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YS c l p k)by(intros c l[]).
pose proof(YaRe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yah bs tx)by(unfold Yah;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:Yq5 tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(YakM tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YS bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YS;lia. }
unfold YS in Gap;lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YaKJ sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite <-Frame;exact Htop. }
destruct(YatC sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(Yack sys b
(YBD sys en b AcOrigin(YFa en b Frame))Origin Pair0)as Pair.
destruct(YaDY sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->YdE b dir(Yin c l))by(intros c l[]).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YF)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaA en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(Yqb en b w0 i0 Live(f_equal(@Yx _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:YaA b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgB pl bo a ->Yfx region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YF)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYv sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(Yk1M input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(OuterKept & h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split].
{ apply(Name(Build_record_table 32 20 24 8));[unfold tx_rows;cbn[List.In];tauto|].
change(Yj b tx 32=panSem.Word(Yv outer));rewrite <-OuterKept;exact(proj2(proj1(proj2 Dir0))). }
split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qdd0.

Module Qbyb.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Open Scope N_scope.
Import QMQ Qh6 Qa4 Qad Qc9 QaI Qdk Qra Qe0 QcnJ QD0 Q91.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Import QaGn QiJ QeS.
Lemma outer_space {F}(s:state 64 F)hp r c:Ybb s hp r ->
Yj s(Yv r)24=panSem.Word c ->
w2n(Yv r)+88+120*w2n c<=w2n hp.
Proof.
intros R C;destruct(Yc4f s hp r R)as(_ & _ & d & D & _ & H & W & K).
rewrite C in D;injection D as <-.
destruct R as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Layout & _).
destruct Layout as((_ & A2 & _) & K1 & K2 & _).
set(cap:=YcT(table_arrays_at r))in *.
assert(Mr:(cap+1)*20<=(cap+1)*table_stride r)by(apply N.mul_le_mono_l;lia).
lia.
Qed.
Definition outer_delta {F}(sys z:state 64 F):Prop:=
exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yaj z tx 32 out /\Yaj z out 24 c /\
room z+160+120*w2n c<=room sys.
Lemma delta_from_directory(sys z:S)bs tx msg fence first owns h0 outer sources:
(forall h,Yo sys h ->w2n h<=w2n tx) ->
w2n tx+72<=w2n(Yv outer) ->
YZ z bs tx msg fence first owns ->Yia z tx h0 outer sources ->
outer_delta sys z.
Proof.
intros Limit Floor Tabs Dir.
pose proof Dir as(Ts & Slot & _).
pose proof Tabs as(hp & old & fresh & warm & Hp & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Rdy & _) & _).
destruct(Yz6 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(Yaj z tx 32(Yv r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & Away).
destruct(YcaY z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|]]].
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
rewrite <-Eq in Floor.
pose proof(outer_space z hp r c Rr Cc)as End.
unfold room,YwO,Yo in *;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;
lia.
Qed.
End Qbyb.

Module QbIw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import Qdd0 Qbyb.
Theorem delta_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaPs start lower ->
forall sys(z:S),reached QG.entry_call start Yar sys ->reached Yar sys YbX z ->lower+1<=clock z ->outer_delta sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yd1E sys z(YN _ _(proj1 M)_ _ Root)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3;pose proof(YaH _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YIq input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:YdZ start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(YaAq start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YadI out start sys o inc inc bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(YfxW out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Limit & Floor & Dir & (owns & Tabs & Cover) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work)). }
exact(delta_from_directory sys z1 bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_delta:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->outer_delta sys z).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys z Root At.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(delta_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(YhN 1 sys) (YhN 1 z)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
End Facts.
End QbIw.

Module Qb0H.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QtB QrX Qvu QpJ QhO QcnE.
Import Qmd.
Import QaDa Qa7H Qcg.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QaGn.
Theorem YjkE input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
reached YbG b YbX z ->YbhM start sys out en packet bs pl rows n bo arr ->
exists tx msg fence first h0 outer sources,Yia z tx h0 outer sources /\
(exists owns,YZ z bs tx msg fence first owns /\ (forall p k,Ydu sources p k ->owns p k)) /\
forall inner,reached YbX z YgD inner ->lower<=clock inner ->
(exists X,YhU inner h0 sources X) /\Ykj z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site
(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q
(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qb0H.

Module Qb0I.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QbEN Qb0H QaGn.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:Yb3 start(lower+1).
Hypothesis Txs:Ygd start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Yjky sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbX z ->lower+1+1<=clock z ->YcU3(lower+1+1)z.
Proof.
intros Root0 At Time.
pose proof(Yad _ _ _ D)as Base.
destruct(Yfcv sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3.
destruct(Ydca input ctxt s0 k lower inc D U P Seeds Txs(Yn _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys & out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys Ybk inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(YjkE input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)
as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs & Cover) & All).
refine(YgdR start z1 bs tx msg fence first owns h0 outer sources _ M(Yn _ _ _ _ _ _ Root0 At)Tabs Cover Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
End At.
Theorem YdBS:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
(forall inc(b:S),reached sys_body sys YeX inc ->reached Ybk inc YbG b ->Yl b=Yl inc ->accounts_at b) /\
(forall z,reached sys_body sys YbX z ->YaOW z)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split.
- intros inc b Route Build Frame.
exact(Yd8c 2 b(YcC8 input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 inc)(YhN 2 b)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ Route)(You 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(YgdW 2 z(Yjky input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 z)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)(N.le_add_l _ _))).
Qed.
Definition system_tail:N:=Ybz1 YaEy.
Definition system_builder_literal:N:=Eval vm_compute in YL3 system_tail.
Lemma system_builder_literal_eq:YL3 system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->Yga C s p b ->Yga C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych YaEw sys_body sys(Yh guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YdBS YdZW))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys Yro s)in At;change(Yga YaEw s Yro system_builder_literal).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
refine(YfdE YaEw z YaEy Mz Hz(Outer z Az)_).
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Root Az)Rate).
Qed.
Print system_builder_literal.
End Qb0I.

Module QcQj.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QpJ QaPE Q0K Qws.
Open Scope N_scope.
Import Qh4 QDk Qt9 QaaI QI6 Q7g QuR QbEN Q5l Qa2v QaRr Qb0I.
Definition economical_price:N:=5888701109531761.
Lemma Yizd:QnC.paid_quote(YaZ YwN)ws_layers Yi1=Some economical_price.
Proof. vm_cast_no_check(eq_refl(Some economical_price)). Qed.
Local Opaque YaZ YwN QnC.paid_quote.
Theorem economical_rate:covered_starts(fun _ _ s0 k=>Ych witness_rate QG.entry_call(set_clock k s0)Yi1 economical_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ decoder_capped ws_environment));intros input ctxt s0 k(D & Env).
refine(QnC.paid_quote_ok _ _ _ _ _ _ _(entry_env _ _ _)Env Yizd).

intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End QcQj.

Module Qdd1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbyb QiJ Qws QaRt.
Import QcQj.
 
Definition scan_byte:N:=86000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:YI outer_loop+row_cost economical_price 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost economical_price n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(YI outer_loop+row_cost 0 0).
revert H;generalize((YI outer_loop+row_cost economical_price 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 economical_price ->
Yga C z YbX(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Ydcq C z economical_price tx out m 1747626 M H Pay Ts Slot Cell _)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdd1.

Module Qad0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa2v QbIw Qdd1 QcQj QOT QiJ.
Definition tx_rate:N:=7000000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YL3 scan_base.
Lemma builder_add d:YL3(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YL3 scan_base);unfold YL3.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych tx_rate Yar sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7)economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga tx_rate s Yro(fixed_builder+scan_byte*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(YPG witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qad0.

Module QczC.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QNY.
Theorem system_rated_frames rate cheap dear:139+storage_cheap<=cheap ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)rate cheap) ->YGj rate YU dear ->
YGj rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear YBY(YBY+98)).
Proof.
intros Cs Cc Split Dear.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Split)(YaI _ _(YaI _ _ Dear Yc7c)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & Rounds) & (Row & Fund) & Facts & Late & Meter & _).
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YaXp 98 cheap dear rate ltac:(lia)Pay(Yc3B input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)
Row _ _ _ Fund).
intros s t q Me G;exact(YcZG s t q Me G).
Qed.

Import QadZ QN7 QKF QMo QLq QaaI Qaek Qael.
Definition low_total:N:=Eval vm_compute in ledger_total 98 YaHv revert_exit YBY(YBY+98).
Theorem low_frames:Ys9 Yi8 ->YGj lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 YaHv revert_exit YBY(YBY+98)).
refine(system_rated_frames _ _ _ _ _(done_rate G)(revert_dear YIk G));vm_compute;discriminate.
Qed.
End QczC.

Module QbL1.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Import Qa1 Qbj Q5k Q1c QaYm Qa6e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import Qafy Qcr Qa7N.
Import QT9 QU QaXr QbQK QaQ QdH QrW Qbu2 QaXb.
Import QdbU QbLT Q0Z QJv Q0K.
Lemma Yfk7(start e:S):mapped start ->
reached QG.entry_call start clear_storage e ->
Y02 e ->Qdx.YbV e YXi(YdrL 0).
Proof.
intros M R(tx & tab & Ts & (_ & Slot) & Root).
destruct Yhch as(D & P & Top & Off).
destruct(Ygb YkC(fun _=>false)Ydbc D P QG.entry_call start e clear_storage(proj1 M)Top Off R destroy_matches)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold Ydbc in N;apply bool_decide_spec in N;subst f.
destruct(YaGE u _ _ _ _(YN _ _(proj1 M)_ _ Path)En)as(_ & a & A).
refine(YcME e 0(path_mapped _ _ _ _ M R)_ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _(or_introl Root))));rewrite E;exact A.
Qed.

Theorem YbP7:YyE(Yh guestFn_set_delegation)YDV Yqd.
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YqP 1 _ YfIJ))).
intros input ctxt s0 k((M & _) & Writers)en At e r t j R Me E N W.
destruct(YioX _ _(proj1 M)At)as(depth & Site & V).
destruct(YgFF _ _(proj1 M)Site)as(prep & Rp & Step & Same).
destruct(Writers _ _ _(You 1 _ _ _ _ Rp)(You 1 _ _ _ _ Step)Same(You 1 _ _ _ _ V))as(_ & _ & _ & Empty & _).
eapply N.le_trans.
- refine(Yfk7 _ _ M(Yn _ _ _ _ _ _ At R)_ r t j E N W).
exact(Empty _(You 1 _ _ _ _ R)ltac:(change(1<=clock e+1);lia)).
- vm_compute;discriminate.
Qed.
End QbL1.

Module QadK.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qdt QG Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QLl Qml Qb6 Qay QQ QJ Qh4 QnC.

Import QaPE QaT8 Qt9 QuR QJ9 Q6k Q5y QbVd Qgi QmQ Qqf QbP QJ QQE Qdn QwZ.
Import QaxC Qau6 QDk QhM Qgl Qa1 QB9 QDV QJv QKE Q1c Q5k.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Import Q0K QUg QuR QczC QaaI QbL1 QKF Qt9 Q6k.
Lemma sign_check:Yg1(YbFr lean_rate(Yae9 Yrg))Yajl=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YbFr Yae9.
Theorem delegation_paid_lower:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Yajl).
Proof.
intros O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(Yeni(Yh guestFn_set_delegation)s lean_rate(Yae9 Yrg)_ Yajl(YhP _ _ sign_check)s(reached_root _ _)).
exact(YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",Yajl)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 YoU)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yh7 YoU)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ycg root start)YoU ->Ych lean_rate root start(Yh guestFn_run_frames)low_total ->
Ych lean_rate root start(Yh guestFn_set_delegation)Yajl ->Yfq lean_rate root start(Ydb low_rows).
Proof.
intros G R D;refine(Ybkn lean_rate root start[] (Yh7 YoU)chain_names(YIu root start YoU G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YLy lean_rate root start[(strlit "set_delegation",Yajl)]_ _ _ _);[refine(YLy lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Ybqk as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjj YDV YDg ->YJF ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall(Ycg QG.entry_call start)YoU /\Yfq lean_rate QG.entry_call start(Ydb low_rows)).
Proof.
intros A C;pose proof(low_frames(Ybki(Y9T YU _ _ A)C))as R.
pose proof(delegation_paid_lower(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Yb9 _ _ _(YaI _ _(Ydi1 A C)(YaI _ _ R D))).
intros input ctxt s0 k(G & Hr & Hd);cbv zeta;pose proof(YdGF _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QadK.

Module Qb0J.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import Qaej QNY.
Import QadZ QN7 QKF QMo QLq QaaI Qaek Qael Qad0 Q5l QadK QUg Q6k.
Definition joint_frames_total:N:=Eval vm_compute in ledger_total 98 YaHv revert_exit YBu(YBu+98).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych lean_rate Yar sys(Yh guestFn_run_frames)joint_frames_total).
Theorem joint_frames:Ys9 Yi8 ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych lean_rate Yar sys(Yh guestFn_run_frames) (ledger_total 98 YaHv revert_exit YBu(YBu+98)))).
refine(hot_frames_from lean_rate YaHv revert_exit _ _(done_rate G) (revert_dear YIk G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:Yjj YDV YDg ->YJF ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(Ybki(Y9T YU _ _ A)C)). Qed.

Lemma YdOH {F} root(start:state 64 F)p n:floor_ok p=true ->Ych lean_rate root start p n ->Ych tx_rate root start p n.
Proof. intros Ok R s At M H;exact(YPG lean_rate tx_rate s p n ltac:(vm_compute;discriminate)Ok M H(R s At M H)). Qed.
Theorem tx_frame_seed:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start Yar sys ->Ych tx_rate Yar sys(Yh guestFn_run_frames)joint_frames_total) /\
Ych tx_rate QG.entry_call start(Yh guestFn_set_delegation)Yajl).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _(joint_frames_hold A C)(delegation_paid_lower(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R & D);split.
- intros sys Root;refine(YdOH _ _ _ _ _(R sys Root));vm_compute;reflexivity.
- refine(YdOH _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
End Qb0J.

Module Qcn3.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import Qaej QNY.
Definition joint_frames_total:N:=Eval vm_compute in ledger_total 98 YaPW YdBQ YBu(YBu+98).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych YCL Yar sys(Yh guestFn_run_frames)joint_frames_total).
Theorem joint_frames:Ys9 Yi8 ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych round_rate Yar sys(Yh guestFn_run_frames) (ledger_total 98 YaPW YdBQ YBu(YBu+98)))).
refine(hot_frames_from round_rate YaPW YdBQ _ _(YeKU G) (Yjkr G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:Yjj YDV YDg ->YJF ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(Ybki(Y9T YU _ _ A)C)). Qed.
End Qcn3.

Module QbL2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qcn3.






















Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yh7 YoU message_rows row_table row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.




End Transaction.
End QbL2.

Module Qdd2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.

Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QQJ QOT Qws Q5l.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:Ycj root start(Yh guestFn_ws_storage_root_of)a ->Ycj root start(Yh guestFn_memeq)n ->
Ych C root start Y1R m ->m<=b+56*C ->
YI Y1R+(n+100)<=b ->
Ych C root start YaxI(YI YaxI+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(YbLG C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]Y1R)(YI YaxI+(a+b))).
refine(YdjA C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(YVC _ _ _ _ _ _ _ M En YdTw)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(YVC _ _ _ _ _ _ _ M En YdTw)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start Y1R _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in *.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
intros r t k E good W;destruct(Rest u Ru Mu Hu r t k E good W)as(P & Y);split;[nia|exact Y]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w & ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=YI Y1R+(n+(b-(YI Y1R+n))))by lia;rewrite Small'.
change(YbLG C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(YI Y1R+(n+(b-(YI Y1R+n))))).
refine(YdjA C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(YVC _ _ _ _ _ _ _ Mu En1 YdtY)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(YVC _ _ _ _ _ _ _ Mu En1 YdtY)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs & X & L & _);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),Qyy.YaCr in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _.
split;reflexivity. }
pose proof(YdF8 _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(YghK C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1)
(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1 & X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with |-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity)end;lia.
Qed.
End Read.
Definition rest_quote:=QnC.paid_quote(YaZ YwN)ws_layers Y1R.
Eval vm_compute in rest_quote.
End Qdd2.

Module QbEW.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.

Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QQJ QOT Qws Q5l Qdd2.
Definition read_flat:=(YNm YwN(Yh guestFn_ws_storage_root_of),YaZ YwN(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YI Y1R+(n+100))(m-56*C)in Some(YI YaxI+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(full_rate C)no_mark 60 Yi1.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Hypothesis Dec:Ycg root start Y25.
Lemma entry_env:Ykr root start(YaZ YwN).
Proof. exact(YfaV root start[Y25](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ych C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ych C root start YaxI n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(read_paid root start C a m r _(YaJn root start YwN entry_env _ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ Qyy.YaCr Q2).
intros s R M H;refine(YPG witness_rate C s Y1R r Rc _ M H _);[vm_compute;reflexivity|].
exact(QnC.paid_quote_ok _ _ _ _ _ _ _ entry_env Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:Y2V f p ->Ych C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ych C root start body n.
Proof. intros D P ps body rt L;unfold Y2V in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:Y2V "ws_get_storage"YaxI. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:Y2V "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:Y2V "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ych C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(YNm YwN)(YaZ YwN)rate no_mark 60 p=Some n ->Ych C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(YNm YwN)(YaZ YwN)rate no_mark root start(YaJn root start YwN entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ych C root start Yi1 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition Ylfl:N:=87000000000000.
Eval vm_compute in entry_rate Ylfl.
End QbEW.

Module Qa0F.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.

Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qws.
Import QbEW QQJ QOT.

Definition economical_price:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate witness_rate with Some n=>n=?economical_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

 
Theorem economical_rate:covered_starts(fun _ _ s0 k=>Ych witness_rate QG.entry_call(set_clock k s0)Yi1 economical_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ decoder_capped ws_environment));intros input ctxt s0 k(D & Env).
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)witness_rate(N.le_refl _)Env _ _ Q).
intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qa0F.

Module QbVr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbyb QiJ Qws QaRt.
Import Qa0F.
 
Definition scan_byte:N:=30000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:YI outer_loop+row_cost economical_price 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost economical_price n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(YI outer_loop+row_cost 0 0).
revert H;generalize((YI outer_loop+row_cost economical_price 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 economical_price ->
Yga C z YbX(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Ydcq C z economical_price tx out m 1747626 M H Pay Ts Slot Cell _)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QbVr.

Module Qb6V.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa2v QbIw QbVr Qa0F QOT QiJ.
Definition tx_rate:N:=7000000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YL3 scan_base.
Lemma builder_add d:YL3(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YL3 scan_base);unfold YL3.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych tx_rate Yar sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7)economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga tx_rate s Yro(fixed_builder+scan_byte*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(YPG witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qb6V.

Module Qcn4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbyb QiJ Qws QaRt.
 
Definition scan_byte:N:=30000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:YI outer_loop+row_cost YaEy 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost YaEy n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(YI outer_loop+row_cost 0 0).
revert H;generalize((YI outer_loop+row_cost YaEy 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 YaEy ->
Yga C z YbX(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Ydcq C z YaEy tx out m 1747626 M H Pay Ts Slot Cell _)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qcn4.

Module QczD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa2v QbIw Qcn4 QiJ.
Definition fixed_builder:N:=Eval vm_compute in YL3 scan_base.
Lemma builder_add d:YL3(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YL3 scan_base);unfold YL3.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych Yd2v Yar sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7)YdZW))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga Yd2v s Yro(fixed_builder+scan_byte*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(YPG YaEw);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta YaEw sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QczD.

Module QbQS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qcn3.

Import QbL2 QczD Qcn4 QRM.
Definition pivot(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Section Surcharge.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(YI p))(surcharge b)
|DecCall key sh f args b=>plus(Some(YI p))(plus(match YauO prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))
|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YI p+flat)else None
|_=>None end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis plain_ok:forall p n,plain p=Some n ->Ych C root start p n.
Hypothesis prices_ok:Ykr root start prices.
Hypothesis rate_ok:Yfq C root start rate.
Hypothesis body_ok:Ych C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ych C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply Ykq in Q as(x & y & [= <-] & Q & ->).
eapply Y8r;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
destruct(has_loop pivot p1).
+ eapply Y8r;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+ eapply Y8r;[exact(paid_seq C _ _ _ _ _ _(plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as <-;apply bool_decide_spec in D;subst.
eapply Y8r;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+ intros ps body rt H;rewrite incorporated_lookup in H;injection H as <- <- <-;exact body_ok.
+ vm_compute;reflexivity.
+ intros;discriminate.
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
rewrite <-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+ injection Qa as <-;exact(YaPT C _ _ _ _ _ _ _ _ _(Y0P C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QRM.Yb5E C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End QbQS.

Module QbBx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaUa QiJ Qh4.
Import Lia.
Definition absent:=excludes_site tail_mark YwL.
Fixpoint follows_scan(p:prog 64):bool:=
if absent p then true else
match p with
| Seq a b => (absent a || floor_ok b) && follows_scan a && follows_scan b
| Dec _ _ _ a => follows_scan a
| DecCall _ _ f _ a => YwL f && follows_scan a
| panLang.Call(Some(None,None))f _ =>
bool_decide(f=strlit "incorporate_tx_into_block") || bool_decide(f=strlit "update_builder_from_tx")
| _=>false end.
Lemma YdbR:follows_scan Yar=true /\
follows_scan(Yh guestFn_incorporate_tx_into_block)=true /\
follows_scan(Yh guestFn_update_builder_from_tx)=true /\
floor_ok YbX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition finishes {F} n p(s:state 64 F):Prop:=exists r t,evaluate(p,s)=(r,t) /\resumes r=true /\(has_heap t ->n<=room t).
Lemma Yhet {F} n p(s:state 64 F)q u:
mapped s ->child_run p s q u ->absent q=false -> follows_scan p=true ->finishes n p s ->
follows_scan q=true /\finishes n q u.
Proof.
intros M Run A.
assert(B:absent p=false).
{ destruct(absent p)eqn:E;[|reflexivity].
pose proof(YDk tail_mark YwL(proj1 tail_scope)p s q u(proj1 M)Run E)as D.
unfold absent in A;congruence. }
destruct Run;cbn[follows_scan];rewrite B;intro Ch;try discriminate Ch;intros(r & t & E & R & K);
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- rewrite H,H0 in E;destruct(bool_decide _)eqn:D in E;[|injection E as <- <-;discriminate R].
split;[exact Ch|]. lazymatch type of E with context[evaluate(?b,?u)]=>destruct(evaluate(b,u))as[a w]eqn:Ex end;injection E as <- <-.
exists a,w;split;[exact Ex|split;[exact R|exact K]].
- rewrite A in Ch;cbn[orb]in Ch;apply Bool.andb_true_iff in Ch as[D _];apply Bool.andb_true_iff in D as[Fl P].
split;[exact P|]. destruct(evaluate(p,s))as[[a|]w]eqn:L.
+ injection E as <- <-;exists(Some a),w;auto.
+ exists None,w;split;[exact L|split;[reflexivity|]].
intro H;destruct(Yip q w t r Fl(YP _ _ _ _ L M)H E R)as[Lt Ht];exact(N.le_trans _ _ _(K Ht)Lt).
- apply Bool.andb_true_iff in Ch as[_ Q];rewrite H in E;split;[exact Q|exists r,t;auto].
- destruct kind as[[[d|][h|]]|];try discriminate Ch.
destruct H as(vs & V & L & T).
split.
+ apply Bool.orb_true_iff in Ch;unfold lookup_code in L;rewrite(proj1 M)in L.
destruct Ch as[C|C];apply bool_decide_spec in C;subst f.
* rewrite incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact(proj1(proj2 YdbR))|discriminate].
* rewrite builder_decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact(proj1(proj2(proj2 YdbR)))|discriminate].
+ rewrite V,L,(proj2(N.eqb_neq _ _)T)in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[a|]w]eqn:X;[destruct a|];cbn beta iota in E;
repeat match type of E with context[if ?b then _ else _]=>destruct b end;
injection E as <- <-;try discriminate R;
solve[eexists;exists w;split;[exact X|split;[reflexivity|exact K]]].
- apply Bool.andb_true_iff in Ch as[D _].
pose proof(Yeh tail_mark YwL(proj1 tail_scope)s f args body ls rt(proj1 M)H D)as X.
unfold absent in A;congruence.
- destruct dst;discriminate Ch.
- apply Bool.andb_true_iff in Ch as[_ Q];split;[exact Q|].
destruct H as(vs & V & L & T).
rewrite V,L,(proj2(N.eqb_neq _ _)T)in E;rewrite ?fix_clock_evaluate,H0 in E.
destruct(_ && _)%bool in E;[|injection E as <- <-;discriminate R].
lazymatch type of E with context[evaluate(?b,?u)]=>destruct(evaluate(b,u))as[a w]eqn:Ex end;injection E as <- <-.
exists a,w;split;[exact Ex|split;[exact R|exact K]].
Qed.

Import Qab QeS QnC QaS Qae.

Theorem Yhk7 {F} (s z t:state 64 F)r:
mapped s ->reached Yar s YbX z ->evaluate(Yar,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YwO;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yar s p u ->absent p=false ->follows_scan p=true /\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 YdbR)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YDk tail_mark YwL(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yhet _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a & w & Ev & G & K)].

destruct(Yip _ _ _ _(proj2(proj2(proj2 YdbR))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End QbBx.

Module Qb6W.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qcn3.

Import QbL2 QczD Qcn4 QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.
Definition YbuC:prog 64:=Seq Y51(panLang.Return(panLang.Const(words.n2w 0))).
Definition YjE3:N:=Eval vm_compute in match row_price[] (Yh7 Yazc) []YbuC with Some n=>n|None=>0 end.


Definition YiCa:N:=Eval vm_compute in 1+(YI YbG+(fixed_builder+0)+YjE3).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::message_rows).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 Yazc)pre_seed chain_names with Some l=>l|None=>[]end.
Lemma pre_rows_are:row_table[] (Yh7 Yazc)pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Definition pre_plain:=deep_quote Yacz del_paid_price(YKK tx_loops(Yh7 Yazc)) (Yh7 Yazc) (Ydb pre_rows)400%nat.
Definition pre_quote:=surcharge YiCa pre_plain(Yh7 Yazc) (Ydb pre_rows).




Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yh7 YoU message_rows row_table row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.


End Transaction.

Example tx_floor_ok:floor_ok Yar=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6W.

Module Qcn5.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import QVY.






Import Qig Qah Qaf Qaa QF9.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qn2 Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.
Import QM8 QqJ.
Import QBG.
Import QdM.

Import QBr.

Import QZ.
Import QbR QqH QdL Qcs QqZ QgK QOy QOs Qta QAt QqW Qcg QbJ.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import Quz QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.
Import QKM Qlq.
Import QKL QSF QTL.
Import Qyn Qgp QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY Qi4.
Import Qy0.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qfn Qvv QAk QwY Qa6 QlT Qai Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q QQA Qdj.
Import Qbme Qaro Qg6 QaPm Qaj QQ QJ Qcn.
Import Qwq QfG.
Import Qad9 QTP QbZ1 Qbod Qboe.
Open Scope N_scope.
Import QaDF.
Import Qa55 QcnH Qcza.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import QY Qa4 Qaq QaI Qvu Qad Qe0 Qc9 QaG QaL.
Lemma YfHR {F}(x y:state 64 F)hp row:
Ybb x hp row ->Yb0(YV row)x y ->
Yj y(Yv row)24=Yj x(Yv row)24.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((A & B & _) & _) & _)Keep.
apply(Keep _ 88 _(or_introl(conj eq_refl eq_refl))).
pose proof(w2n_lt hp);unfold YA;rewrite Yq by lia;lia.
Qed.
Definition Yg1R(b s:S)tx:Prop:=exists mid tab,
reached YbG b YbX mid /\
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) /\
Yj mid tx 32=panSem.Word tab /\Yj s tx 32=panSem.Word tab /\
Yj s tab 24=Yj mid tab 24.
Theorem Yk2q Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX(Q:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
Yso(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaA sys v prev ->
(forall w0 i w q,YaA sys w0 i ->YaA en w q ->Yo6 tx i q) ->
YAj b ->
Yq0 sys b ->(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev) ->
YbT b tx ->named_storage_index_covered b initialX ->
Ydc b bs tx buf arr msg owns initialX ->
YdB b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
Yfd initialX origin b hp registry regions packet /\YiX b hp dir registry regions initialX /\
YkA registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ (Ymb tx prev c k /\(forall p0 k0,Q p0 k0 ->YS p0 k0 c k))) /\
forall ad r,registry ad r ->
(forall c k,YV r c k ->Ymb tx prev c k /\(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)) /\Ymb tx prev ad 24 /\(forall p0 k0,Q p0 k0 ->YS p0 k0 ad 24)) /\
exists ix,FLOOKUP(globals b)(Yae true)=Some(ValWord(Yv ix)) /\
Yas ix=60 /\Yq3 b hp parts records zones ix) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(YbG,b)=(None,final) ->
let High:=Ydz(Ydr arr)item in

Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
(forall c len,Q c len ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\YV q c len) ->
YdE b dir(YpO Q) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)) ->
(forall c len,Q c len ->Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)) ->
w2n bs+80<=w2n bo ->YIy sys bs arr(Yyc bs prev)Inner ->
memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx ->
(forall q,Inner q ->target_clear sys bs tx arr q ->
Yb0(YV q)sys b /\(forall c k,YV q c k ->Q c k)) ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
forall s,reached Ybk en(Yh guestFn_merge_tx_into_block)s ->
Yl s=Yl final ->
Yg1R b s tx.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros InputOrder Sponge DirFloor Words Each Limit0 End0 Carry BsBo Registry Dom Byte Snap Targets CellName LogName BufferName.
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
pose proof OldCache as(h & Ptr & _).
pose proof(YbhP input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words Each Limit0 End0 Carry)as(Finished & EarlyB).
intros s Site Fe.

destruct Finished as(mid & last & rv & hp0 & outer & sources & _ & Seen & _ &
(Ts & Slot & (Ready & _) & _) & _ & _ & _ & _ & Eq & _ & _ & _ & _ & _ & _ & Keep).
assert(Fin:Yl s=Yl last)by exact(eq_trans Fe Eq).
exists mid,(Yv outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_ & _ & Tx & Wouter).
split.
- change(Yj(Yl s)tx 32=panSem.Word(Yv outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yj(Yl s)(Yv outer)24=Yj mid(Yv outer)24);rewrite Fin.
exact(YfHR mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
Qed.
End Qcn5.

Module QcQk.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Open Scope N_scope.
Import Qajl.
Import Qa55 QdcH.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import Qcn5.
Theorem Yk2z packet input ctxt s0 fuel(sys en b final s:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar sys ->reached Yar sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
evaluate(YbG,b)=(None,final) ->lower<=clock final ->
reached Ybk en(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbO sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
YbvE packet sys out en b bs pl rows n bo arr) ->
YdZ start en bs arr ->
exists tx,Yg1R b s tx /\exists extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Run Late Site Fe NibOrder Sponge PL Key BO Bound BA Prior Sites Cached.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YF)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YR1 start en(proj1 M)R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(YaA0 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbR b hp ws item)by(change(YbR(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaH _ _ _ _ ToEn);pose proof(YaH _ _ _ _ Build);pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(YaEL start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key Yayu ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YVd _ _ _ Code Route key J).
exact(YVd _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(YaC8 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir & DirFrame).
destruct(YaLC start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)Ybz=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)Ybz=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YaKI sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,YH1 Inner c l ->
forall p k,Private p k ->YS c l p k).
{ intros c l(q & Iq & Seg)p k Part.
destruct(Installed q Iq)as((_ & Sep & _) & _).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(YaRe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX(YH1 Inner)
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yah bs tx)by(unfold Yah;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:Yq5 tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(YakM tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YS bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YS;lia. }
unfold YS in Gap;lia. }
set(Q:=YH1 Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\YV q c l).
{ intros c l(q & Iq & Seg).
destruct(Installed q Iq)as((Pos & _) & Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YaKJ sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite <-Frame;exact Htop. }
destruct(YatC sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(Yack sys b
(YBD sys en b AcOrigin(YFa en b Frame))Origin Pair0)as Pair.
destruct(YaDY sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->YdE b dir(Yin c l)).
{ intros c l(q & Iq & Seg).
destruct(Installed q Iq)as((Pos & _) & _).
apply(YY3 en b dir(Yin c l)Frame).
exact(Yae6 en dir(Yin c l)tx(Transfer _(proj2(proj2(Pos c l Seg))))). }
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0(q & Iq & Seg).
destruct(Installed q Iq)as((_ & _ & Away) & _).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
assert(Carry:forall c len,Q c len ->Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)).
{ intros c len J;exact(YZ5 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len Tabs(Watch c len J)(ReadsB c len J)). }
assert(Targets:forall q,Inner q ->target_clear sys bs tx arr q ->
Yb0(YV q)sys b /\(forall c k,YV q c k ->Q c k)).
{ intros q Iq _;split.
- intros c k a Seg Cell;exact(Keep c k a(ex_intro _ q(conj Iq Seg))Cell).
- intros c k Seg;exists q;auto. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YF)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgB pl bo a ->Yfx region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YF)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYv sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
assert(LiveEntry:YaA en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(Yqb en b w0 i0 Live(f_equal(@Yx _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:YaA b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }
exists tx.
split.
exact(Yk2q Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P ltac:(lia)Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
NibOrder Sponge ltac:(lia)Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
exact(Yg12 Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P ltac:(lia)Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
NibOrder Sponge ltac:(lia)Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
Qed.
End QcQk.

Module Qdd3.
Import QWF QaX Qat Qag Qbe QfI Qbd Qvy Qdf Qbv Qav QaW QazD QKy Qc0 QaZ Qq8 QaJ QyX QG4 QrK QaHU Qch QaU QcR QauB Qah QqC Qa4e QbB.



Import Qdt Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qb6 Qjw QrN Qwv.
Import QDB QXU QaXm Qj8 Qa4f QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qbs QaI QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qa3 QeP Qav8.
Import Qav9 QapD Qea.
Import QaiB Qara Qe0.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Q4D QlE Qmx.
Import QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.
Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Import Qwr Qqb QAl QCN.
Import Qp2 Qxg Qf7 Qt3 QeJ Qyr QTg QbE QtY QjU Qje Qae QIe QwF QOA.
Import Qbj Qkm Qnb Qcc Qap Qlo Qa1 QaQ Qa5 Qa81.
Import Qra Qc9 Qcd Qu7 Qr3 Qim Qamm QBf Qx2 Q1c.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
 
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.

Import QnD Qd9 QbBs Qafy Qav9 QapD Qbdl QbPj Qbxh Qatu Qac4 Qa4c QajG QtA QoG Qapc QdP Qls QbCH Qwy Q5k Q1c Qat4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay3 QY QbjF QFe Qs5 QbD Q0O QtH QbVe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YLN:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).

Import Qcn5 QaQQ Qatu.
Lemma YhVN {F}(initial:state 64 F)owns bs ts arr others Src bw ow m:mapped initial ->forall off s t,List.In off Y3c ->
reached QG.entry_call initial(YAH off)s ->
seeded owns bs ts arr others Src bw ow s /\Yj s ow 24=panSem.Word m ->
evaluate(YAH off,s)=(None,t) ->
seeded owns bs ts arr others Src bw ow t /\Yj t ow 24=panSem.Word m.
Proof.
intros M off s t I At[Seed Cell]Run;split;[exact(Yg3a initial owns bs ts arr others Src bw ow M off s t I At Seed Run)|].
destruct Seed as(hp & old & T & _ & Co & _).
destruct(YddP off I)as(b & x & Ib & Ob & Ix & Ox & Wd & Ne).
destruct(YcDS initial s t hp owns bs ts arr old others off b x M At Ib Ob Ix Ox Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
destruct(YbAv s hp owns bs ts arr old others ow T Co)as(q & J & Eq & Ready).
rewrite <-Eq in Cell|-*;rewrite <-Cell;apply(YfHR s t hp q Ready).
intros p k addr Segment W;refine(Keep p k addr _ W).
right;exists q;split;[rewrite !List.in_app_iff;tauto|exact Segment].
Qed.
Theorem YjFs {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow m:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhn x hp owns bs ts arr old others ->YSx x hp old others Src bs ts bw ow ->
Yj x ow 24=panSem.Word m ->outer_entries x(w2n m).
Proof.
intros M At T S Count;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u v Ru Ev.
assert(Ps:YbWM merge_stage=true)by(vm_compute;reflexivity).
destruct(YcXW x merge_stage u Cx Ps Ru)as[L|(site & c & args & ls & rt & _ & _ & _ & _ & E)];[|vm_compute in E;discriminate E].
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L.
rewrite installed_union_order in At,L.
destruct(Ydsc(fun z=>seeded owns bs ts arr others Src bw ow z /\Yj z ow 24=panSem.Word m)initial
(YhVN initial owns bs ts arr others Src bw ow m M)Yv7 Y3c x merge_stage u
(fun _ I=>I)At(conj(ex_intro _ hp(ex_intro _ old(conj T S)))Count)eq_refl L)
as[(off & I & E & _)|(y & Ry & (Sy & Cy) & Ly)];[unfold YAH in E;rewrite merge_stage_shape in E;discriminate E|].
destruct(YaSe y merge_stage u eq_refl(or_introl eq_refl)Ly)as(o & b & Eo & _ & Eb & Re & Which).
destruct(YdVU y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(-> & -> & _).
assert(Eu:u=set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y)).
{ destruct Which as[(_ & E)|(v2 & _ & Lw)];[exact E|exfalso].
pose proof(YeLq _ _ _ _ Lw ltac:(vm_compute;reflexivity))as X;rewrite(proj1(proj2 stage_rest_clean))in X;discriminate X. }
destruct Sy as(h & old2 & Ty & _ & Co & _).
destruct(YbAv y h owns bs ts arr old2 others ow Ty Co)as(q & Iq & Aq & Rq).
destruct(YeXh y h q Rq)as(n & Cell & Le);rewrite Aq in Cell.
rewrite Cy in Cell;injection Cell as <-;exists m;split;[|apply N.le_refl].
subst u;pose proof(Yb73 y h q Rq)as _.
destruct(QbjF.load_word _ _ v Ev)as(n2 & ->).
assert(Yj y ow 24=panSem.Word n2).
{ refine(Ym5(set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y))_(ow+n2w 24)%w n2 _ Ev).
refine(Ybc _ _ ow(n2w 24)_);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
congruence.
Qed.
End Qdd3.

Module Qdd4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcQk Qcn5 Qbyb QbIw Qa83 QiJ QbBx QY QpJ QhO.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,
reached Yar sys YbX z /\
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
Yj z tx 32=panSem.Word tab /\Yj s tx 32=panSem.Word tab /\
Yj s tab 24=Yj z tab 24.
Theorem YjFe input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaPs start lower ->
forall sys(s:S),reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->lower+1<=clock s ->
exists bs tx arr extra H Old,Y2d s bs tx arr extra H Old /\outer_receipt sys s tx.
Proof.
intros D start U P Scans sys s Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Ygow sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & final & Route & Build & Frame & Run & Site & Fe & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(YaH _ _ _ _ Build)as T3.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
pose proof(YaH _ _ _ _ Route)as T4.
destruct(YIq input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:YdZ start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(YaAq start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YadI out start sys o inc inc bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(Yk2z out input ctxt s0 k sys inc b final s bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Run ltac:(lia)Site Fe
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx & Link & extra & H & Old & Seed);[|exact Before|].
2:{ exists bs,tx,arr,extra,H,Old;split;[exact Seed|].
destruct Link as(z & outerTab & Rz & Info);exists z,outerTab;split;[|exact Info].
exact(Yn _ _ _ _ _ _ Route(Yn _ _ _ _ _ _ Build Rz)). }
intros o Init To;exact(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work)).
Qed.

Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
 
Theorem YlA7:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys merge_program s ->
exists bs tx arr extra H Old,Y2d s bs tx arr extra H Old /\outer_receipt(YhN 1 sys)s tx).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys s Root At.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
destruct(YjFe input ctxt s0(k+1)0 D U1 P1 Scans(YhN 1 sys) (YhN 1 s)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ At) (N.le_add_l _ _))as(bs & tx & arr & extra & H & Old & Seed & Link).
exists bs,tx,arr,extra,H,Old;split;[exact(Ye5E 1 s _ _ _ _ _ _ Seed)|exact Link].
Qed.
End Facts.
End Qdd4.

Module QcQl.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QnD Qd9 QbBs Qafy Qav9 QapD Qbdl QbPj Qbxh Qatu Qac4 Qa4c QajG QtA QoG Qapc QdP Qls QbCH Qwy Q5k Q1c Qat4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation YLN:=(Yh guestFn_htab_union_into).
Import Qa3 Qaa Qao Qb6R QbVe Qdx.

Lemma Yiuu {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:
mapped initial ->reached QG.entry_call initial YLN(set_locals ls(dec_clock s)) ->
code s=Yi ->Yhn s hp owns bs ts arr old others ->
List.In off Y3c ->YJ(YAH off)(strlit "htab_union_into")args ->
QJ.entry_call s(strlit "htab_union_into")args YLN ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))YLN(union_allowance inner_limit).
Proof.
intros M Root C T Off(_ & <-)En.
destruct(YddP off Off)as(bspec & tspec & Ib & Ob & It & Ot & Wd & _).
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT).
destruct(Ybg s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YaJT s _ bs off(Yv dst)Bs(conj Dd Sd)),(YaJT s _ ts off(Yv src)Ts(conj Ds Ss))in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Fen:Yl en=Yl s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yv dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yv src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:Yay en hp dst).
{ change(Yay(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcS en hp owns(dst::rows)).
{ apply(YWJ s en hp owns _ Fen);exact(Yaf5 s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yas src=Yas dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yv dst<>Yv q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }

destruct(YcXM s hp owns bs ts arr _ others src T Isrc)as(n & Cell & Le).
exact(Yf4a initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem Ygbq {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:
mapped initial ->reached QG.entry_call initial union_body en ->
Yl en=Yl s ->
Ya en(strlit "src")(Yv src) ->Ya en(strlit "dst")(Yv dst) ->
List.In src(old++o1++o2) ->Yas src=Yas dst ->Yay s hp dst ->
Yhn s hp owns bs ts arr old(o1++dst::o2) ->
Yj en(Yv src)24=panSem.Word n ->w2n n<=inner_limit ->
Qdx.YbV en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:Yay en hp dst)by(change(Yay(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:YcS en hp owns(dst::rows)).
{ apply(YWJ s en hp owns _ Fen);exact(Yaf5 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yv dst<>Yv q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(Yf4a initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem YfPX {F}(initial x:state 64 F)hp owns bs ts arr old others q c:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhn x hp owns bs ts arr old others ->
YbKG q=true ->lreach merge_program x q c ->
(exists off,List.In off Y3c /\q=YAH off /\
forall args ls rt,YJ q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YLN ls rt ->
reached QG.entry_call initial YLN(set_locals ls(dec_clock c)) ->
Qdx.YbV(set_locals ls(dec_clock c))YLN(union_allowance inner_limit)) \/
exists y,reached merge_program x Yv7 y /\YcBU owns bs ts arr others y /\lreach Yv7 y q c.
Proof.
intros M At T N L.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(Ydsc(YcBU owns bs ts arr others)initial(Yg8R initial owns bs ts arr others M)Yv7 Y3c x q c
(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off & I & -> & h & old2 & Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(Yiuu initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QcQl.

Module QdTf.
Import QWF QaX Qat Qag Qbe QfI Qbd Qvy Qdf Qbv Qav QaW QazD QKy Qc0 QaZ Qq8 QaJ QyX QG4 QrK QaHU Qch QaU QcR QauB Qah QqC Qa4e QbB.



Import Qdt Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qb6 Qjw QrN Qwv.
Import QDB QXU QaXm Qj8 Qa4f QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qbs QaI QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qa3 QeP Qav8.
Import Qav9 QapD Qea.
Import QaiB Qara Qe0.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Q4D QlE Qmx.
Import QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.
Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Import Qwr Qqb QAl QCN.
Import Qp2 Qxg Qf7 Qt3 QeJ Qyr QTg QbE QtY QjU Qje Qae QIe QwF QOA.
Import Qbj Qkm Qnb Qcc Qap Qlo Qa1 QaQ Qa5 Qa81.
Import Qra Qc9 Qcd Qu7 Qr3 Qim Qamm QBf Qx2 Q1c.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
 
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.

Import QnD Qd9 QbBs Qafy Qav9 QapD Qbdl QbPj Qbxh Qatu Qac4 Qa4c QajG QtA QoG Qapc QdP Qls QbCH Qwy Q5k Q1c Qat4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay3 QY QbjF QFe Qs5 QbD Q0O QtH QbVe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YLN:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import Qb6R QcQl.
Lemma YjH6 {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
YaEP owns bs ts arr o b key src(Yl u2) ->evaluate(miss_arm,u2)=(None,w2) ->
forall locals2 dw,mapped initial ->
reached QG.entry_call initial YLN(set_locals locals2(dec_clock w2)) ->
FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->
FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->
FLOOKUP locals2(strlit "src")=Some(ValWord src) ->
Qdx.YbV(set_locals locals2(dec_clock w2))YLN(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YVt,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(YamY x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yapx x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(Ycu x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold YA in Cw;lia. }
destruct(Y2O x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:Yv qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybb x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YP _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YaJx in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(YcA8 w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>YJw x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>YJw w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:YgQ w1(Yv rb)(n2w 20*n2w 8)%w Q).
{ apply(YUR w1 _ _ P Q);[|apply(Y59 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysd x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YhJ w1(Yv qt)key)by(apply(Yb06 x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCd w1 rb)by exact(YXY x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Ya7w w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).


intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
set(old':=pre++Ydt rb new::post).
assert(ReadyD:Yay fs stop dst).
{ apply(Ysd w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(YcXM fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n & Cell & Le).
exact(Ygbq initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdTf.

Module QdTg.
Import QWF QaX Qat Qag Qbe QfI Qbd Qvy Qdf Qbv Qav QaW QazD QKy Qc0 QaZ Qq8 QaJ QyX QG4 QrK QaHU Qch QaU QcR QauB Qah QqC Qa4e QbB.



Import Qdt Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qb6 Qjw QrN Qwv.
Import QDB QXU QaXm Qj8 Qa4f QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qbs QaI QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qa3 QeP Qav8.
Import Qav9 QapD Qea.
Import QaiB Qara Qe0.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Q4D QlE Qmx.
Import QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.
Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Import Qwr Qqb QAl QCN.
Import Qp2 Qxg Qf7 Qt3 QeJ Qyr QTg QbE QtY QjU Qje Qae QIe QwF QOA.
Import Qbj Qkm Qnb Qcc Qap Qlo Qa1 QaQ Qa5 Qa81.
Import Qra Qc9 Qcd Qu7 Qr3 Qim Qamm QBf Qx2 Q1c.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
 
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.

Import QnD Qd9 QbBs Qafy Qav9 QapD Qbdl QbPj Qbxh Qatu Qac4 Qa4c QajG QtA QoG Qapc QdP Qls QbCH Qwy Q5k Q1c Qat4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay3 QY QbjF QFe Qs5 QbD Q0O QtH QbVe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YLN:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import Qb6R QcQl.
Import QbN QdTf QaQQ.
Theorem YkU2 {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YRl owns bs ts arr o b(Yl s) ->
lreach YX2 s site c ->YJ site(strlit "htab_union_into")args ->
QJ.entry_call c(strlit "htab_union_into")args YLN ls rt ->
mapped initial ->reached QG.entry_call initial YLN(set_locals ls(dec_clock c)) ->
Qdx.YbV(set_locals ls(dec_clock c))YLN(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YX2 in At.
destruct(Qd9.lreach_first _ _ _ _ At)as[(-> & _)|(q & u & Edge & Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(Ycsx s _ _ _ C A)as(-> & aw & idx & Ho & Lt & Li)end.
destruct(YhlC _ _ _ _ Tail Call)as((w & G & Nz) & Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yl u0=Yl en)
by exact(YBX(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qa4b.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YP _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(YamY x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(YbAv x0 h owns bs ts arr old others ow Tx Co)as(q1 & _ & Aq & Rq).
destruct(Yb73 x0 h q1 Rq)as(keys & stride & K & S0);rewrite Aq in K,S0.
assert(Ien:Y72 en ow Src)by exact(Ycp6 x0 en ow Src Dm Mm Iv).
destruct(YcUU en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)
as[Ev|(key & src & Ev & Psrc & Krow)].
{ exfalso;apply Nz;cbn[YaW9 eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as <-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))
by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:YaEP owns bs ts arr o b key src(Yl u)).
{ destruct(YamY en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yc7i en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YKE in Reach.
destruct(Qd9.lreach_first _ _ _ _ Reach)as[(-> & _)|(q2 & u1 & Edge2 & Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Ycn0 u _ _ _(proj1 Mu)A)as(-> & bw' & key' & Lbw & Ek & Lt2 & Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yl g0=Yl eg)by exact(YAJ eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YKh m H)as(f & val & Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in *.
unfold Yaf2 in Rest.
destruct(Qd9.lreach_first _ _ _ _ Rest)as[(-> & _)|(q3 & u2 & Edge3 & Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in * end.
assert(M2:mapped z2)by exact(YP _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yl z2=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Yaal by congruence;rewrite Yaal by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Yaal by discriminate;rewrite YaA9;reflexivity. }
clearbody z2.
destruct(Qd9.lreach_first _ _ _ _ Rest3)as[(-> & _)|(q4 & w2 & Edge4 & Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(YgrQ _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(Qd9.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5 & w5 & Edge5 & _)];[|inversion Edge5].
destruct Call as(_ & <-).
pose proof(YP _ _ _ _ Br M2)as Mw.
destruct(YbAA w2 _ _ _(proj1 Mw)Into)as(_ & dw & sw & Ldw & Es & Ld & Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybl(strlit "s")(If YSy miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as <-;reflexivity);subst sw.

intros Mi Ren.
change(evaluate(If YSy miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YSy=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YSy;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(YjH6 initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(YcU _ _ _ _ Br)as(zv & EvalZ & ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as <-.
assert(Edw:dw=val)by(rewrite YaA9 in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YJw x0 h others v /\~Src v /\v<>Yv q1)in Ov.
destruct(Y2O x0 h owns bs ts arr old others bw Tx Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Values:Ywi x0 bw P).
{ pose proof(YbLw x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:Ywi eg bw P)by(apply(YbLi x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YOj eg g0 _ Run2)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(YQM eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q & Iq & Aq2 & Bq & Rq2) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(YcXM x0 h owns bs ts arr old others qs Tx Iqs)as(n & Cell & Le).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite <-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st)in * end.
assert(Fx0:Yl en2=Yl x0)by(change(Yl z2=Yl x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(Ygbq initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq2 Tx _ Le).
+ unfold Ya;rewrite Aqs;exact Lsrc.
+ unfold Ya;rewrite Aq2;exact Ld.
+ change(Yj(Yl en2) (Yv qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdTg.

Module Qdd5.
Import QWF QaX Qat Qag Qbe QfI Qbd Qvy Qdf Qbv Qav QaW QazD QKy Qc0 QaZ Qq8 QaJ QyX QG4 QrK QaHU Qch QaU QcR QauB Qah QqC Qa4e QbB.



Import Qdt Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qb6 Qjw QrN Qwv.
Import QDB QXU QaXm Qj8 Qa4f QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qbs QaI QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qa3 QeP Qav8.
Import Qav9 QapD Qea.
Import QaiB Qara Qe0.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Q4D QlE Qmx.
Import QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.
Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Import Qwr Qqb QAl QCN.
Import Qp2 Qxg Qf7 Qt3 QeJ Qyr QTg QbE QtY QjU Qje Qae QIe QwF QOA.
Import Qbj Qkm Qnb Qcc Qap Qlo Qa1 QaQ Qa5 Qa81.
Import Qra Qc9 Qcd Qu7 Qr3 Qim Qamm QBf Qx2 Q1c.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
 
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.

Import QnD Qd9 QbBs Qafy Qav9 QapD Qbdl QbPj Qbxh Qatu Qac4 Qa4c QajG QtA QoG Qapc QdP Qls QbCH Qwy Q5k Q1c Qat4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qay3 QY QbjF QFe Qs5 QbD Q0O QtH QbVe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YLN:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import Qb6R QcQl.
Import QdTg QaQQ.
Theorem YgoQ {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhn x hp owns bs ts arr old others ->YSx x hp old others Src bs ts bw ow ->
Ycj merge_program x YLN(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(Yn _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(YcXW x YLN u Cx(proj2(proj2 union_shape))Ru)as[L|(site & c & args & ls & rt & L & Here & En & -> & _)];[exfalso;exact(Yfgy x u L)|].
assert(Ns:YbKG site=true)by(destruct site;try reflexivity;contradiction).
destruct(YfPX initial x hp owns bs ts arr old others site c M At T Ns L)as[(off & _ & _ & H)|_];[exact(H args ls rt Here En Root)|].
destruct(Ye97 initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off & I & ->)|(y & Ry & Sy & Ly)].
{ destruct(YfPX initial x hp owns bs ts arr old others(YAH off)c M At T Ns L)as[(off2 & _ & _ & H)|(y & Ry & (h & o2 & Ty) & Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(YaSe y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o & b & _ & _ & _ & _ & [(E & _)|(v & _ & Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(YdlQ _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(YaSe y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o & b & Eo & _ & Eb & Re & [(-> & _)|(v & Ev & Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(YdVU y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io & Ib & Inv0).
destruct(QbjF.load_word _ _ v Ev)as(v0 & ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in *.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in *.
assert(R2:reached merge_program x storage_loop e2).
{ refine(Yn _ _ _ _ _ _ Ry(Yn _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|
exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YN _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 YgoD)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st /\YRl owns bs ts arr o b(Yl st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->
reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->
evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra & Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(YwQ _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(Yfgl merge_program x owns bs ts arr o b Cx
(fun u v r' flag key src Ru=>YcW1 initial owns bs ts arr _ _ M(Qa4c.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(Yn _ _ _ _ _ _ At Ru))
(dec_clock a)z r(Yn _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
* rewrite(Yblm e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
* rewrite(Yblm e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
* destruct Nr as[-> | ->];exact Logic.I. }
destruct(YcXo _ _ e2 Inv site c I0 Step Lw)as[(-> & _)|(st & w & (Rs & Is) & G & Nz & Ck & Lr)].
+ contradiction.
+ pose proof(Body st w Rs G Nz Ck)as Rb.
refine(YkU2 initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(Yn _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
* rewrite(Yblm e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
* rewrite(Yblm e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End Qdd5.

Module QdTh.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QU QY Qvy Qdf Qbv Qac QaP Qav QaW QazD Qbs QcE QKy QaM Qc0 QaB QaZ Qq8 QaD QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR Qj8 QauB ProtectedGlobal Qah QqC Qa4e QaPb QaQ6 QaOD Qay QaH Qab QbB.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Open Scope N_scope.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation listing:=(listed(YavS++YajM)).
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.
Open Scope N_scope.
Import Qat4.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:Ycj merge_program s YA9 n ->@Ykr F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as <-|contradiction].
assert(E:p=YA9).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YA9,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _ <- _;reflexivity. }
subst p;exact Sites.
- exact(Yfu _ _ _ _(YN6 _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Lemma price_round:Ycj merge_program s YA9 n ->Ycj merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k & Q & Le).
intros u r t j At M E Good W.
pose proof(Y4f merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:Ycj merge_program s YA9 n ->outer_entries s M ->
Ycj merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:Qdx.YbV u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in *.
assert(Exact:Qdx.YbV u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YbdB;intros v V.
destruct(Outer u v At V)as(c & -> & Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YbdB;intros z Z;cbn[eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in *.
assert(Mx:mapped x)by exact Map.
apply(YGN _ finish _ 2 x Mx);[|exact(@Ye7 F _ YN6 finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(YbQa c)Le)].
refine(@YcAt F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(price_round Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YI(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->Ycj merge_program s YA9 n ->outer_entries s M ->
Qdx.YbV s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m & Q & Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply Y3M;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as <- <-;exact(price_stage M Sites Outer). }
pose proof(Y4f merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in *;lia.
Qed.
End Budget.
End QdTh.

Module Qb6X.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcQk Qcn5 Qbyb QbIw Qa83 QiJ QbBx QY QpJ QhO.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,
reached Yar sys YbX z /\
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
Yj z tx 32=panSem.Word tab /\Yj s tx 32=panSem.Word tab /\
Yj s tab 24=Yj z tab 24.

Import Qdd3 Qdd4 Q5k Q1c Qab.
Import words.
Import Qdd5 Qb6R QdTh.
Definition Yakd:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Definition Y8d:N:=875000000000.
Lemma YjES m d:120*m<=d ->priced_merge(union_allowance inner_limit)m<=Yakd+Y8d*d.
Proof.
intros D.
assert(Unit:merge_step+union_allowance inner_limit<=Y8d*120)by(vm_compute;discriminate).
change Yakd with(priced_merge(union_allowance inner_limit)0);unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite <-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem Yfe0:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys merge_program s ->
forall d,(forall z,reached Yar(YhN 1 sys)YbX z ->room sys<=room z+d) ->
Qdx.YbV s merge_program(Yakd+Y8d*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YlA7 Ydh Yf7)
(YqP 1 _(transaction_delta Ydh Yf7))))).
intros input ctxt s0 k(Facts & Link & Delta)sys s Root At d Bound.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Link sys s Root At)as(bs & tx & arr & extra & H & Old & (hp & old & others & Src & bw & ow & T & Seed & _) & z & tab & Rz & Tz & Oz & Os & Same).
destruct(Delta(YhN 1 sys)z(You 1 _ _ _ _ Root)Rz)
as(tx0 & tab0 & m & G & (_ & O) & (_ & Count) & Budget).
rewrite Tz in G;injection G as <-;rewrite Oz in O;injection O as <-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as <-.
change(room z+160+120*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof((YgoQ _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(YjFs _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply YjES;lia.
Qed.
End Facts.
End Qb6X.

Module Qb6Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaUa QiJ Qh4.
Import Lia.

Import QbBx.
Import QD0.
Lemma YiEW {F} rate price byte(s:state 64 F):
mapped s ->has_heap s ->floor_ok Yar=true ->
(forall d,(forall z,reached Yar(YhN 1 s)YbX z ->room s<=room z+d) ->
Yga rate s Yar(price+byte*d)) ->
Yga(rate+byte)s Yar price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(Yip _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yar(YhN 1 s)YbX z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(Yhk7(YhN 1 s)z(YhN 1 t)r M R(YaXf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
Qed.
End Qb6Y.

Module QczE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT.
Import QJ9 QLz.
Import Qbqn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition list_specs:specs:=[(strlit "access_list_payload_len",Ygt 5331109037302060416746);(strlit "auth_list_payload_len",Ygt 34753665834868795242671);(strlit "auth_payload_len",Ygt 2000);
(strlit "tx_put_u256",Ygt 13100);(strlit "rlp_encode_word",Ygt 390);(strlit "rlp_list_header_len",Ygt 200);(strlit "rlp_encode_list_header",Ygt 390);
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end) (fun vs v=>YNy vs v /\Yat2 vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct YdfC as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[refine(row_spec F _ _ _ _ _ D1 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D2 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YyI F _ _ _ _ _ D4(YdOi F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(Yd0s F)|apply specs_nil].
Qed.
Definition grants_price:N:=34753666000000000000000.
Theorem grants_work F:@Ycm F YI(Yh guestFn_tx_put_authorizations)grants_price.
Proof.
refine(YaeZ list_specs 30 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i /\a<=34753665834868795252671+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i & p & q & -> & Ch & Co);pose proof(Yamo(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w |- _=>exact(YaJk _ 120 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition access_price:N:=11000000000000000000000.
Theorem access_work F:@Ycm F YI(Yh guestFn_tx_put_access_list)access_price.
Proof.
refine(YaeZ list_specs 60 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i /\a<=5331109037302060426746+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i & p & q & -> & Ch & Co);pose proof(Yamo(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with |- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>
assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;
apply(YfE(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];
intros l u' e(j & p' & q' & -> & Ch' & Co');pose proof(Yamo keys 32 j eq_refl Ch')as Top';unfold YjN in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_ /\Yat2[_;_;panSem.Val(Word(n2w 32))]_ |- _=>destruct S as[_ S];unfold Yat2 in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(YaJk _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(YcpN _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w |- _=>exact(YaJk _ 24 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QczE.

Module QdTi.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Qbc QA2 Qat QZ Qav Qap QaC Qdr Qak QaF QaJ.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qfi Qnr.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qok.
Import QiT Qaa QbN Qbd.
Import QBO.
Import Qo3.
Import QaH Qtt QdG Qoy Qbp QCW QiU Qor Qdi QaK QgZ Qa5 Qf2 Que.
Import Qb3 Qay QN QT QU QQ.
Import Qa1 QJ QG3 QxP QbP.
Import Qi2 Qnj QTk Qtx QDG Qqg QCR QDC QBd QPT QuR.
Import QI6 QuJ Qgi Qgl QmQ.
Import Qaue QUg QDk QaxC Qau6.
Import QLl Qdn Qb6 QJ9 QaUV QavZ QbVa Qa7I QaOT Qbqn QaJ5 Qb6x QpK Qml Qdt QQE QwZ QCU Qh4 QnC.
Import QczE QaPE Q0K.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step(l:list(mlstring*N))f:=match FLOOKUP Yi f with None=>l|Some(_,(p,_))=>
match Yl0(Yh7 l)2 p with Some n=>(f,n)::l|None=>l end end.
Definition signing_plan:=List.map strlit["tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::YoU.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yi Ybr0 Yl0 Yh7.
Lemma signing_step_ok l f:List.Forall(Ycg root start)l ->List.Forall(Ycg root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(Yl0 _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in *;rewrite D in D0;injection D0 as <- <- <-.
exact(YQU root start _ 2(YIu _ _ l G)p n Q).
Qed.
Theorem signed_list_ok:List.Forall(Ycg root start)YoU ->List.Forall(Ycg root start)signed_list.
Proof.
intros G;rewrite <-signed_list_checked.
apply(YoB signing_step(List.Forall(Ycg root start))signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|exact G]].
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(Yfu root start _ _(access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(Yfu root start _ _(grants_work F)).
Qed.
End Over.
Eval vm_compute in List.map snd(List.firstn 15 signed_list).
End QdTi.

Module Qb6Z.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau Qay QaH Qtt Qaf Qao Qaw QhL.

Import Qb0s QbkA Qb6G Qa1w QbsO Q0K.
Import Qt9 QmQ QjV Qgi Qgl QhM QkJ Qqf QnC QaVJ QbB QpJ Qbd QaP QaU Qch Qbi QU QaPE QaT8 QiJ QdG Qts Qh4 QzC QvI Qab.

Import QcnV Qczr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QbsW Qad0.
Theorem deletions_paid:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>Ych tx_rate QG.entry_call(set_clock k s0)Qa1w.Y7D del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YbFu(set_clock k s0)YamD))by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YbEI A B)Dels))).
intros input ctxt s0 k(Facts & (L & _) & Count);unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(YIu QG.entry_call(set_clock k s0)YoU L)as E.
rewrite <-del_paid_is;refine(Yem6 _ M tx_rate item_price Yc7g YamD _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps & rt & D);exact(E _ ps Ybth rt item_price D YeCf).
- exact(YNd QG.entry_call _[]_ E(List.Forall_nil _)_ _ YgZj).
Qed.
End Qb6Z.

Module QcQm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QsF QN QT QJ Qaf QQ Qam Qab Qaa Qac Qat Qbr QaV Qd7 Qadw QaL Qao Qae Qad Qiu QbM QX5 Qdl QaY Qah QU QZ QaM Qaj.
Open Scope N_scope.
Import Qwe Qdf Qh2 Qf2.
Import Qhj.
Import QaP Qa0Z QjN.
Import QG Qty QiB Qf9 Qdw QcA Qax Qbs QaB QbL Qi3 QbT Qaq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Open Scope N_scope.
Import QaM Qab QaiF.
Import Qmb Qao Qah ProtectedGlobal Qbt Qbu Qbe Qcv QG Qae QbL Qat Qwe Qdw QU QjN Qac QQ Qaj Qaf.
Import Ast.
Import QN QT Qam Qa2 Qfk QaBx Qbs QaB Qad QZ Qaa QJ QbL.
Import SourceSemantics Parameters.
Import alignment.
Import QaiF QYx QiJ Qh4.
Local Opaque evaluate Yi.
 
Lemma YhFe {F}(gate last:state 64 F)ret hp:
mapped gate ->Yo gate hp ->w2n hp<=w2n Yy ->
evaluate(YbCr,gate)=(Some(panSem.Return ret),last) ->
ret=ValWord hp /\Yo last(Yaa hp(n2w 24)) /\
w2n hp+24<=w2n(Yaa hp(n2w 24))<=w2n Yy.
Proof.
intros Mg H High Out;unfold Yo in H.
destruct(Ya8 _ _ _ _ _ _ _ _ Out)as(vs & alloc & ls & rt & val & z & fin & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 Mg),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(dst & Ptr & Grow & Cap & -> & Mem & G)end.
change(Yo gate dst)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow High);change(w2n(n2w 24:word 64))with 24 in Grow.
match type of Tail with evaluate(_,?entry)=_=>set(u:=entry)in * end.
destruct(YaB Yebp YcH1 u fin ret eq_refl Tail)as(mid & Copy & Ret).
assert(Mu:mapped u)by(exact(YP _ _ _ _ Alloc Mg)).
destruct(YcW u mid None _ _ Copy)as(p & ls & rt & rv & v & (xs & Args & Look & _) & Body & Frame & Loc).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(YMn(set_locals ls(dec_clock u))v _(proj1 Mu)Body)as Globals.
assert(Dst:Ya mid(strlit "addr")hp).
{ unfold Ya;rewrite Loc;unfold u;cbn[YCU set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YLD _ _ _ _ Ret)as ->.
unfold YcH1 in Ret;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite Dst in Ret;destruct(_<=?_)in Ret;[injection Ret as <-|discriminate Ret].
split;[reflexivity|split].
- unfold Yo;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 24))));rewrite(f_equal(@globals _ _)Frame:globals mid=globals v),Globals.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 24))));rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity].
- exact(conj Grow Cap).
Qed.
Theorem Ylqx {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(YkB,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
ret=ValWord hp /\Yo t(Yaa hp(n2w 24)) /\w2n hp+24<=w2n(Yaa hp(n2w 24))<=w2n Yy.
Proof.
intros M H Cap E NZ.
destruct(YcLb _ _ _ _ recovery_capture_path YkB s s t ret(reached_root _ _)E NZ)
as(gate & last & Path & Visit & _ & Run).
pose proof(YeSs _ _(Ybw _ 4)_ _ _ _ _ Path(proj1 M)authority_capture_globals)as Heap.
assert(Hg:Yo gate hp)by(unfold Yo;rewrite Heap;exact H).
destruct(Yjy _ _ _ _ _ Path _ _ Run)as(end1 & E1 & Frame1);rewrite E in E1;injection E1 as <-.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Mark & R & Tail & ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock gate))z(Var Global(strlit "heap_ptr"))hp val Hg Mark)as(-> & ->).
match type of Tail with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Slot:Ya entry(strlit "mark")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcLb _ _ _ _ recovery_release_path YkB s entry fin ret R Tail NZ)
as(release & end2 & Path2 & At2 & Keep & Run2).
assert(Slot2:Ya release(strlit "mark")hp)by(unfold Ya;rewrite(Keep _(or_introl eq_refl));exact Slot).
destruct(Yjy _ _ _ _ _ Path2 _ _ Run2)as(end3 & E3 & Frame2);rewrite Tail in E3;injection E3 as <-.
destruct(YaB YeZr YbCr release end2 ret eq_refl Run2)as(alloc & Release & Out).
destruct(Yc5g release alloc hp(YN _ _(proj1 M)_ _ At2)Slot2 Release)as(Ptr & _).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Release))as Site.
destruct(YhFe alloc end2 ret hp(path_mapped _ _ _ _ M Site)Ptr Cap Out)as(Val & Top & Size).
split;[exact Val|split;[|exact Size]].
unfold Yo;rewrite(f_equal(@globals _ _)Frame1:globals t=globals fin),(f_equal(@globals _ _)Frame2:globals fin=globals end2);exact Top.
Qed.
Theorem YkAA {F}(s t:state 64 F)ret:mapped s ->has_heap s ->
evaluate(YkB,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->room t+24<=room s.
Proof.
intros M(low & hp & H & _ & Cap)E NZ.
destruct(Ylqx s t hp ret M H Cap E NZ)as(_ & Top & Lo & Hi).
rewrite(YD9 s hp H Cap),(YD9 t _ Top Hi);lia.
Qed.
End QcQm.

Module Qdd6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Open Scope N_scope.
Import Qd3 QYx QcQm QiJ Qh4.
Local Opaque evaluate Yi.
 
Example recovery_floor:floor_ok YkB=true.
Proof. vm_compute;reflexivity. Qed.
Example recovery_entry:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YkB,One)).
Proof. vm_compute;reflexivity. Qed.
Section Split.
Context {F:Type}.
Variables C hi:N.
Variable slot:mlstring.
Variable root:prog 64.
Variable start:state 64 F.
Definition YaLX p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Ya s slot(n2w 0) ->Yga C s p b.
Definition banked(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k+owed C r t<=b+C*room s /\(resumes r=true ->has_heap t) /\(r=None ->Ya t slot(n2w 0) \/k+hi+C*room t<=b+C*room s).
Definition bank p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Ya s slot(n2w 0) ->banked s p b.
Lemma YfkZ(s:state 64 F)key v:key<>slot ->Ya s slot(n2w 0) ->Ya(set_var key v s)slot(n2w 0).
Proof. intros Ne Z;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[contradiction(Ne Bad)|exact Z]. Qed.
Lemma kept_zero(u:state 64 F):Ya u slot(n2w 0+n2w 0)%w ->Ya u slot(n2w 0).
Proof. rewrite(proj1 WORD_ADD_0);auto. Qed.
Lemma YkLJ(x:state 64 F)key o:key<>slot ->Ya x slot(n2w 0) ->Ya(set_locals(res_var(locals x)(key,o))x)slot(n2w 0).
Proof. intros Ne Z;unfold Ya;cbn[set_locals locals];destruct o;cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _)as[Bad|_];try exact Z;contradiction(Ne Bad). Qed.
Lemma YdiZ:bank panLang.Skip 1.
Proof.
intros s Re M H Z r t k E Nt W;rewrite evaluate_eqn in E;injection E as <- <-;rewrite Ybn in W;injection W as <-.
split;[cbn[owed resumes];change(YI panLang.Skip)with 1;lia|split;[intros _;exact H|intros _;left;exact Z]].
Qed.
Lemma zero_bound(s:state 64 F)v:eval s(panLang.Const(n2w 0))=Some v ->Ya(set_var slot v s)slot(n2w 0).
Proof. intro V;injection V as <-;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]. Qed.
Lemma YcGb p a:Ych C root start p a ->YaLX p a.
Proof. intros P s Re M H _;exact(P s Re M H). Qed.
Lemma zero_guard p a:let g:=Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0))in YaLX(If g p panLang.Skip)(YI(If g p panLang.Skip)+(1+a)).
Proof.
intros g s Re M H Z r t k E Nt W.
assert(G:eval s g=Some(ValWord(n2w 0)))by(unfold g;cbn[eval];rewrite Z;vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite Ybn in W;cbn[work_layer]in W;rewrite G in W;rewrite<-?Ybn in W.
change((if negb(bool_decide((n2w 0:word 64)=n2w 0))then evaluate(p,s)else evaluate(panLang.Skip,s))=(r,t))in E.
change(Ylp(YI(If g p panLang.Skip))(if negb(bool_decide((n2w 0:word 64)=n2w 0))then source_work YI p s else Some 1)=Some k)in W.
assert(Nb:bool_decide((n2w 0:word 64)=n2w 0)=true)by(vm_compute;reflexivity);rewrite Nb in E,W.
cbn[negb]in E,W;rewrite evaluate_eqn in E;injection E as <- <-.
change(Some(YI(If g p panLang.Skip)+1)=Some k)in W.
assert(Hk:k=YI(If g p panLang.Skip)+1)by(clear -W;congruence);subst k.
split;[cbn[owed resumes];lia|intros _;exact H].
Qed.
Lemma zero_dec key sh e q n:key<>slot ->YaLX q n ->YaLX(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Ne Q s Re M H Zs r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H(YfkZ s key v Ne Zs)o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma Yhs0 sh e q n:e=panLang.Const(n2w 0) ->YaLX q n ->Ych C root start(Dec slot sh e q) (YI(Dec slot sh e q)+n).
Proof.
intros He Q s Re M H r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (slot,v))s)with(set_var slot v s)in *.
destruct(evaluate(q,set_var slot v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var slot v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q(set_var slot v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H(zero_bound s v(eq_trans(f_equal(eval s)(eq_sym He))V))o z j B Nt J)as(P & G).
change(room(set_var slot v s))with(room s)in P.
split;[change(YI(Dec slot sh e q)+j+owed C o z<=YI(Dec slot sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma zero_bind key sh f args q a b:key<>slot ->
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ych C root start body a) ->YaLX q b ->
YaLX(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros Ne P Q s Re M H Zs r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Ych C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;
try solve[injection W as <-;injection E as <- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl) (YfkZ(set_locals(locals s)z)key v Ne Zs)o2 y h Qe)as(X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as <- <-;injection W as <-;split;[lazymatch goal with |-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma zero_seq p q a b:nested_stride slot p=Some 0 ->YaLX p a ->YaLX q b ->YaLX(Seq p q) (1+(a+b)).
Proof.
intros Same P Q s Re M H Zs r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H Zs)as Ps.
pose proof(YhS slot p 0 Same s _ Zs)as Kept;
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YP _ _ _ _ L M) (Y eq_refl) (kept_zero _ Kept)_ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YdiX e p q a b:bank p a ->bank q b ->
bank(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q s Re M H Zs r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|split;discriminate]].
rewrite <-?Ybn in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in *.
- destruct(YaQ YI q s)as[j J];rewrite J in W;injection W as <-.
destruct(Q s Edge M H Zs _ _ _ E Nt J)as(X & Y & Z1);split;[lia|split;[exact Y|intro N0;destruct(Z1 N0)as[Z2|Z2];[left;exact Z2|right;lia]]].
- destruct(YaQ YI p s)as[j J];rewrite J in W;injection W as <-.
destruct(P s Edge M H Zs _ _ _ E Nt J)as(X & Y & Z1);split;[lia|split;[exact Y|intro N0;destruct(Z1 N0)as[Z2|Z2];[left;exact Z2|right;lia]]].
Qed.
Lemma Yfta p q a b:bank p a ->YaLX q b ->Ych C root start q hi ->YaLX(Seq p q) (1+(a+b)).
Proof.
intros P Q Dear s Re M H Zs r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H Zs)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y & _);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y & [Z|Rich]);[exact eq_refl|..];cbn[owed resumes]in X.
+ destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YP _ _ _ _ L M) (Y eq_refl)Z _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
+ destruct(Dear u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YP _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma Yfs9 key args rest a y:let f:=strlit "recover_authority" in let test:=Cmp NotEqual(Var Local key)(panLang.Const(n2w 0))in let q:=If test rest panLang.Skip in
key<>slot ->Ycj root start YkB a ->Ych C root start rest y ->y+hi<=C*24 ->
bank(DecCall key One f args q) (YI(DecCall key One f args q)+(a+(YI q+1))).
Proof.
intros f test q Ne P Q Cap s Re M H Zs r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(body=YkB)as ->.
{ unfold lookup_code in L;rewrite(proj1 M)in L;change(FLOOKUP Yi f)with(FLOOKUP Yi(strlit "recover_authority"))in L;rewrite recovery_entry in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(entry:=set_locals ls(dec_clock s))in *.
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key One f args q s YkB ls rt En))as Rb.
pose proof(YFS C root start YkB a recovery_floor P entry Rb M H)as Bd.
destruct(evaluate(YkB,entry))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI YkB entry)as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);pose proof(P entry o z j Rb M B Good J)as Flat;change(room entry)with(room s)in X.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;
try solve[injection W as <-;injection E as <- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|split;[try discriminate;intros _;exact(Y eq_refl)|discriminate]]].
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|split;discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
match type of W with context[source_work _ q ?e0] =>set(next:=e0)in * end.
assert(Zn:Ya next slot(n2w 0))by exact(YfkZ(set_locals(locals s)z)key v Ne Zs).
assert(Kn:FLOOKUP(locals next)key=Some v)by(unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]).
destruct v as[[w]|fs|nm fs];cbn[shape_of]in S1;try discriminate S1.
assert(Reach:reached root start q next)by exact(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)).
destruct(YaQ YI q next)as[h Hw];rewrite Hw in W.
destruct(evaluate(q,next))as[o2 y0]eqn:Qe;injection E as <- <-;injection W as <-.
pose proof(evaluate_eqn q next)as Q1;rewrite Qe in Q1;unfold q in Q1;cbn[evaluate_body]in Q1.
assert(T0:eval next test=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1))).
{ unfold test;cbn[eval];rewrite Kn;cbn;destruct(bool_decide(w=n2w 0))eqn:Bw;[apply bool_decide_spec in Bw;subst w|];cbn;rewrite ?Bw;reflexivity. }
rewrite T0 in Q1.
unfold q in Hw;rewrite Ybn in Hw;cbn[work_layer]in Hw;rewrite T0 in Hw;rewrite<-?Ybn in Hw.
destruct(bool_decide(w=n2w 0))eqn:Bw.
- cbn in Q1,Hw;rewrite evaluate_eqn in Q1;cbn[evaluate_body]in Q1;injection Q1 as -> ->.
injection Hw as <-.
split;[lazymatch goal with |-_+owed C _ ?w<=_=>change(owed C None w)with(C*room z)end;change(YI q)with 4;lia|split;[intros _;exact(Y eq_refl)|intros _;left]].
exact(YkLJ next key _ Ne Zn).
- assert(N1:bool_decide((n2w 1:word 64)=n2w 0)=false)by(vm_compute;reflexivity).
cbv beta iota in Q1,Hw,T0;try match type of Q1 with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Q1;cbn[negb]in Q1 end;try match type of Hw with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Hw;cbn[negb]in Hw end.
assert(Edge:reached root start rest next).
{ pose proof(branch_run test rest panLang.Skip next(n2w 1)T0)as Br;match type of Br with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Br;cbn[negb]in Br end;exact(reached_child _ _ _ _ _ _ Reach Br). }
destruct(YaQ YI rest next)as[j2 J2];rewrite J2 in Hw;assert(Hh:h=4+j2)by(change(Some(4+j2)=Some h)in Hw;clear -Hw;congruence);clear Hw;subst h.
destruct(Q next Edge Mz(Y eq_refl)o2 y0 j2(eq_sym Q1)good J2)as(X2 & Y2).
assert(W0:ValWord w<>ValWord(n2w 0))by(intro Bad;injection Bad as Bad;pose proof(proj2(bool_decide_spec(w=n2w 0))Bad)as Bt;congruence).
pose proof(YkAA entry z(ValWord w)M H B W0)as Took;change(room entry)with(room s)in Took.
assert(Mul:C*room z+C*24<=C*room s)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Took).
change(room next)with(room z)in X2.
split;[lazymatch goal with |-_+owed C _ ?w0<=_=>change(owed C o2 w0)with(owed C o2 y0)end;try(change(YI q)with 4);lia|split;[exact Y2|intros ->;right]].
cbn[owed resumes]in X2;lazymatch goal with |-_+C*room ?w0<=_=>change(room w0)with(room y0)end;try(change(YI q)with 4);lia.
Qed.
End Split.
End Qdd6.

Module Qbvn.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import Qd3 QYx Q6k QcQm Qdd6.
Local Opaque evaluate source_work.
 
Local Abbreviation slot:=(strlit "authority").
Definition under(p:prog 64):prog 64:=match p with Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>b|_=>panLang.Skip end.
Definition first_part(p:prog 64):prog 64:=match p with Seq a _=>a|_=>panLang.Skip end.
Definition taken(p:prog 64):prog 64:=match p with If _ a _=>a|_=>panLang.Skip end.
Definition opened:=under YLY.
Definition checks:=under(under(under(under(under opened)))).
Definition check_one:=first_part checks.
Definition YdmA:=first_part(under checks).
Definition recovering:=first_part(under(under checks)).
Definition closing:=under(under(under checks)).
Definition commits:=taken(first_part closing).
Definition advance:=under closing.
Definition recovered:=taken(under(taken(taken recovering))).
Definition YcJv(p:prog 64):exp 64:=match p with Dec _ _ e _|If e _ _=>e|_=>panLang.Const(n2w 0)end.
Definition bound_shape(p:prog 64):shape:=match p with Dec _ sh _ _=>sh|_=>One end.
Definition Yeef(p:prog 64):list(exp 64):=match p with DecCall _ _ _ l _=>l|_=>[]end.
Definition ea:=YcJv YLY.
Definition eb:=bound_shape(under opened).
Definition ec:=YcJv(under opened).
Definition ed:=Yeef(under(under opened)).
Definition ee:=Yeef(under(under(under opened))).
Definition ei:=YcJv(under(under(under(under opened)))).
Definition eg:=YcJv recovering.
Definition eh:=YcJv(taken recovering).
Definition ej:=Yeef(taken(taken recovering)).
Example Ybgl:let q:=Dec(strlit "cid_ok")One ei checks in
YLY=Dec(strlit "auth")One ea opened /\opened=Dec slot One(panLang.Const(n2w 0))(Dec(strlit "cid")eb ec(DecCall(strlit "cz")One(strlit "u256_is_zero")ed(DecCall(strlit "cfit")One(strlit "u256_fits_word")ee q))) /\
checks=Seq check_one(Seq YdmA(Seq recovering closing)) /\
recovering=If eg(If eh(DecCall(strlit "rec")One(strlit "recover_authority")ej(If(Cmp NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)))recovered panLang.Skip))panLang.Skip)panLang.Skip /\
closing=Seq(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)advance.
Proof. repeat split. Qed.
Example item_strides:nested_stride slot check_one=Some 0 /\nested_stride slot YdmA=Some 0 /\nested_stride slot(first_part closing)=Some 0.
Proof. repeat split;vm_compute;reflexivity. Qed.
Definition YaXS C m p:option N:=paid_quote C(YNm m) (YaZ m) (YaM9 C m)no_mark 60 p.
Definition cheap_item C m:option N:=
match YaZ m(strlit "u256_is_zero"),YaZ m(strlit "u256_fits_word"),YaZ m(strlit "recover_authority")with Some z,Some w,Some v=>
match YaXS C m check_one,YaXS C m YdmA,YaXS C m recovered,YaXS C m closing,YaXS C m advance with Some a,Some b,Some y,Some hi,Some s=>
if y+hi<=?C*24 then Some(60+z+w+v+a+b+s)else None |_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>
paid_quote C(YNm m) (YaZ m) (YaM9 C m) (loop_mark(YI YVu+(YI YVu+n)*Yj2 120))60 YauA end.
Local Opaque YvG sharp_rows Yii Yi paid_quote.
Example flat_floors:floor_ok(Yh guestFn_u256_is_zero)=true /\floor_ok(Yh guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_is_zero"))=Some(Yh guestFn_u256_is_zero) /\
option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_fits_word"))=Some(Yh guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:Yoa.
Hypothesis Env:Ykr root start(YaZ m).
Lemma part_ok p n:YaXS C m p=Some n ->Ych C root start p n.
Proof.
intro Q;unfold YaXS in Q.
assert(N0:forall q j,List.In(q,j) (marked_regions no_mark p) ->Ych C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(YNm m) (YaZ m) (YaM9 C m)no_mark root start(YaJn root start m Env)Env(YciY root start C m Env)60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some body ->floor_ok body=true ->YaZ m f=Some n ->
forall ps b rt,FLOOKUP Yi f=Some(ps,(b,rt)) ->Ych C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(YFS C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Lemma cheap_item_ok n:cheap_item C m=Some n ->Ych C root start YLY n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q]end.
destruct(_<=?_)eqn:Cap in Q;[|discriminate Q];apply N.leb_le in Cap.
destruct Ybgl as(S1 & S2 & S3 & S4 & S5);destruct item_strides as(T1 & T2 & T3).
set(hi:=n6)in *.
assert(Tail:YaLX C slot root start closing(1+(YI(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(YcGb C slot root start _ _(part_ok _ _ E6))]. }
pose proof(Yfs9 C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate)
(Env _ _ _ _ _ recovery_entry E1)(part_ok _ _ E4)Cap)as Rec.
pose proof(YdiX C hi slot root start eh _ _ _ _ Rec(YdiZ C hi slot root start))as Rec2.
pose proof(YdiX C hi slot root start eg _ _ _ _ Rec2(YdiZ C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(Yfta C hi slot root start _ _ _ _ Rec3 Tail(part_ok _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(YcGb C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(YcGb C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(Yhs0 C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(Y8r C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with |-context[YI ?p]=>let v:=eval vm_compute in(YI p)in change(YI p)with v end.
lia.
Qed.
Local Opaque YauA YVu YLY.
Theorem low_rate_ok n:low_rate C m=Some n ->Ych C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold low_rate in Q;destruct(cheap_item C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok k I)as Item.
set(l:=YI YVu+(YI YVu+k)*Yj2 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)YauA) ->Ych C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Yebl C root start k Item). }
exact(paid_quote_ok C(YNm m) (YaZ m) (YaM9 C m) (loop_mark l)root start(YaJn root start m Env)Env(YciY root start C m Env)60%nat YauA n N1 Q).
Qed.
End Low.
 
Definition Yjz1 d:list(mlstring*N):=(strlit "destroy_storage",d)::List.tl Yi8.
Definition YjzS:N:=10^14.
Definition Ycr1:N:=45*10^13.
Definition Yb3g:N:=6968872646136526584954.
Lemma low_checked:Yg1(low_rate Ycr1(Yae9(Yjz1 YjzS)))Yb3g=true.
Proof. vm_cast_no_check(eq_refl true). Qed.


Local Opaque low_rate Yae9.
 
End Qbvn.

Module QbVs.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qdt QG Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QLl Qml Qb6 Qay QQ QJ Qh4 QnC.

Import QaPE QaT8 Qt9 QuR QJ9 Q6k Q5y QbVd Qgi QmQ Qqf QbP QJ QQE Qdn QwZ.
Import QaxC Qau6 QDk QhM Qgl Qa1 QB9 QDV QJv QKE Q1c Q5k.
Open Scope N_scope.
Import Q0K QUg QuR QczC QaaI QbL1 QKF Qt9 Q6k.
Import QadK Qbvn.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
 
Lemma marked_checked:Yg1(low_rate Ycr1(Yae9 Yrg))Yb3g=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YjCT:Yg1(low_rate lean_rate(Yae9 Yrg))Yb3g=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Yae9.
Theorem delegation_at_rate C n:Yg1(low_rate C(Yae9 Yrg))n=true ->Ya9G ->
covered_starts(fun _ _ s0 k=>Ych C QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)n).
Proof.
intros Q O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yh guestFn_set_delegation)s C(Yae9 Yrg)_ n(YhP _ _ Q)s(reached_root _ _)).
exact(YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm)).
Qed.
Theorem Yipn:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Yb3g).
Proof. exact(delegation_at_rate _ _ YjCT). Qed.
End QbVs.

Module QbL3.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ych C QG.entry_call start Yd1 b ->Ycj QG.entry_call start YeU(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start Yd1 u ->has_heap u).
{ intros u Ru;destruct(Ybtj start u 0 Ms Base U P(N.le_0_l _)Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yal tx_guard s)eqn:En.
2:{ change YeU with(While tx_guard Yd1)in Work;rewrite Ybn in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as <-;lia. }
assert(Entry:has_heap s /\ room s<=251658241).
{ unfold Yal in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start Yd1(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(Ybtj start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(YD9 s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard Yd1(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X & _);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Yd1))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:YGj C Yd1 b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Price))).
intros input ctxt s0 k(D & Facts & Row).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End QbL3.

Module Qdd7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qb0J.

Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.

Import Qb6W Qb6X Qb6Y QD0.
Import QdTi Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg QbL3.
Theorem tx_frame_seed:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start Yar sys ->Ych tx_rate Yar sys(Yh guestFn_run_frames)joint_frames_total) /\
Ych tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qbvn.Yb3g).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _(joint_frames_hold A C)(Yipn(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R & D);split.
- intros sys Root;refine(YdOH _ _ _ _ _(R sys Root));vm_compute;reflexivity.
- refine(YdOH _ _ _ _ _ D);vm_compute;reflexivity.
Qed.

Definition sign_tx:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y50)::signed_list).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",Qbvn.Yb3g)]).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 sign_tx)pre_seed chain_names with Some l=>l|None=>[]end.
Lemma pre_rows_are:row_table[] (Yh7 sign_tx)pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Definition pre_plain:=deep_quote Yacz del_paid_price(YKK tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:N:=Eval vm_compute in match row_price[] (Yh7 sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(Yakd+0)+exit_fee).
Definition small_entry:N:=Eval vm_compute in 1+(YI YbG+(fixed_builder+0)+small_exit).
Definition both_bytes:=scan_byte+Y8d.
Definition small_quote:=surcharge small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows).
Definition small_flat:N:=Eval vm_compute in match small_quote Yar with Some n=>n|None=>0 end.
Lemma Ylfe:YOa(small_quote Yar)small_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yh7 YoU message_rows row_table row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.
Theorem both_local:List.Forall(Ycg QG.entry_call start)YoU ->Ych tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qbvn.Yb3g ->
YaaG QG.entry_call start tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
(forall sys,reached QG.entry_call start Yar sys ->Ych tx_rate Yar sys(Yh guestFn_run_frames)joint_frames_total) ->
Ych tx_rate QG.entry_call start Y7D del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->
forall d,Ych tx_rate Yar x YaiT(fixed_builder+scan_byte*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga tx_rate x Yar(small_flat+both_bytes*d).
Proof.
intros G Rows Loops Receipt Merge Frames Sweep x Rx Mx Hx d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply signed_list_ok;refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq tx_rate Yar x(Ydb pre_seed))by exact(Y38 _ _ _ _ _ _ _ YcNt(Frames x Rx) (Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))).
pose proof(Ybkn tx_rate Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)pre_seed pre_rows Seed pre_rows_are)as Paid.
assert(Marked:forall p,Yacz p=true ->Ych tx_rate Yar x p del_paid_price).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ych tx_rate Yar x p n).
{ exact(deep_quote_ok Yacz del_paid_price _ _(Ydb pre_rows)400%nat tx_rate Yar x(YNd Yar x tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych tx_rate Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych tx_rate Yar x short_exit exit_fee).
{ exact(Yatu tx_rate Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych tx_rate Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS tx_rate Yar x merge_program(Yakd+Y8d*d)ltac:(vm_compute;reflexivity)Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(fixed_builder+scan_byte*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(fixed_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
exact(surcharge_ok small_entry pre_plain _ _ _ _ _ _ Plain E Paid Body Yar small_flat(some_value _ _ Ylfe)x(reached_root _ _)Mx Hx).
Qed.
End Transaction.

Import QbL3.
Definition both_rate:=tx_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:N:=Eval vm_compute in match row_price[] (Yh7 YoU)both_iteration_rows Yd1 with Some n=>n|None=>0 end.
Definition both_transactions_price:N:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YOa(row_price[] (Yh7 YoU)both_iteration_rows Yd1)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ycg QG.entry_call start)YoU ->Ych both_rate QG.entry_call start Yar small_flat ->
Ych both_rate QG.entry_call start Yd1 both_iteration_flat.
Proof.
intros G P;refine(Yatu both_rate QG.entry_call start[] (Yh7 YoU)both_iteration_rows Yd1 both_iteration_flat(YIu _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Y38 _ _ _ _ _ _ _ YcNB P(Y38 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yakm _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YPG decode_rate both_rate _ _ _ _ _ Ms Hs(Qbvl.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Theorem YhNI:Yjj YDV YDg ->YJF ->phase_ok Transactions both_transactions_price.
Proof.
intros G Bl;
assert(D:Ydrn)by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).
rewrite <-both_price_is;apply arena_loop_covered.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YbEI G Bl)(YaI _ _ covered_row_counts(YaI _ _ covered_receipt(YaI _ _(transaction_merge_work Ydh Yf7)(YaI _ _(transaction_builder_delta Ydh Yf7)(YaI _ _(YaI _ _(Yfe0 Ydh Yf7)D)(YaI _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k(Facts & (L & _) & Counts & Receipt & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(YiEW tx_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta;refine(both_local _ M L Rows(tx_loops_ok _ M Counts Dels L)Receipt Merge Frames Sweep x Rx Mx Hx d(Bld x Rx d _)_).
- intros z Rz;exact(Delta(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.

Print both_iteration_flat.
End Qdd7.

Module QcQn.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaC Qat QaP QaL QaF QZ Qad Qtc Qaf QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak.
Import QdR Qgt Qsj Qcq QkP QaT Qcu Qpw Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QiB QcA QfE Qf9.
Import Qcm Qn0 Qab QaJ Qf1 QaW Qfw QaKY QaMI.
Import QgV Qb3 Qac QhD QbG Qib Qag Qaa Qau QdC QcB Qai QaN.
Import Qcx Qwr QCB QvA QpJ QhO QKW QJP QLF QD0.
Import QGn QMc QKm QJV Q7g Qaca Q91.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT QaH Qay Qtt QN QT QQ QJ Qaj QeI.
Import QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv.
Import Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ Qyp.
Import QLY QMU QM1 Qa1 QwN Qxn Qtk QhZ QcS QNf Qdn.
Import QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam.
Import QkM Qqt QkE QsZ QjV Qgi Qgl QrN Qqf QhM Qaq2 QI6.
Import Qml Qb6.
Import string.
Import QUo QLl Qdt QG3 QbP QpT QPo QsE Q5z Q6B QD7 QDk.
Import QDB QbEK QbBr QvI QoY QXL QmQ QaDZ.

Import Qu1 QnN QaX Qae QcL Qaw QiJ Qh4 QaRr QnC QaKr Qyy QAL Qa3C Qb0t.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa4S Qbmu.
Local Opaque Qbmu.receipt_extra Yl0 YPe.
Import Qae Qaw QbkB Qbmp Q0K QiJ Qa4S Qbhg QaSb Qt9 QuR QbQP.
Theorem Yd07 {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Ysy u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ refine(YkX system_mark start u Ysy 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(YD9 u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem YkJz {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YaoM u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ refine(YkX YgTz start u YaoM 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(YD9 u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem requests_rated_small C s c t:YGj C(Yh guestFn_process_unchecked_system_transaction)s ->YaGd s=Some c ->YayX c=Some t ->
phase_ok Requests(200+Qbmu.receipt_extra+t+C*251658241).
Proof.
intros S Qc Qt;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _ QaKr.covered_table S))).
intros input ctxt s0 k((D & Facts) & (Env & Sys)).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(Ya65 _ _ _ _ _(QbQP.requests_paid C _ _ Env c t(checked_paid C _ _ Env s c Sys Qc)Qt)u r z j At Mu(Ye0f _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(YkJz _ u M B U P At));lia.
Qed.
Definition requests_price:N:=Eval vm_compute in 200+Qbmu.receipt_extra+Qbmp.requests_tail+YCL*251658241.
Lemma requests_price_is:200+Qbmu.receipt_extra+Qbmp.requests_tail+YCL*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjj YDV YDg ->YJF ->YaSb ->Ycco ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small YCL system_flat Qbmp.requests_checked Qbmp.requests_tail(system_paid G Bl M B) (some_value _ _(proj1 Qbmp.Ycy0)) (some_value _ _(proj2 Qbmp.Ycy0))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+YCL*251658241.
Lemma small_system_eq:system_flat+YCL*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjj YDV YDg ->YJF ->YaSb ->Ycco ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D & Facts) & Sys).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(Ya65 _ _ _ _ _ Sys u r z j At Mu(Ydb7 _ u M B U P At)E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ YCL(Yd07 _ u M B U P At));lia.
Qed.
End QcQn.

Module Qbvo.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QbEN Qb0H QaGn.
Import Qb0I Qa0F QQJ QRx QOT.
Definition system_tail:N:=Ybz1 economical_price.
Definition system_builder_literal:N:=Eval vm_compute in YL3 system_tail.
Lemma system_builder_literal_eq:YL3 system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->Yga C s p b ->Yga C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych witness_rate sys_body sys(Yh guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YdBS economical_rate))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys Yro s)in At;change(Yga witness_rate s Yro system_builder_literal).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
refine(YfdE witness_rate z economical_price Mz Hz(Outer z Az)_).
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Root Az)Rate).
Qed.
Print system_builder_literal.
End Qbvo.

Module QcQo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaSb QcL Qaw QdC Qax.
 

Import QadK QcQn QbkB Qbmp Qa4S Qws Q5l QbEN Qa2v QaRr Qbmu Qbvo QOT QaaI.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Ysy sys ->Ych lean_rate Ysy sys YaiT Qbvo.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(Yb9 _ _ _ Qbvo.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YPG witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",Qbvo.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yh7 system_list)system_rows Ysy with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yh7 system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YOa(row_price[] (Yh7 system_list)system_rows Ysy)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yh7 YoU low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(Ycg QG.entry_call start)YoU ->Yfq lean_rate QG.entry_call start(Ydb low_rows) ->
(forall sys,reached QG.entry_call start Ysy sys ->Ycj Ysy sys merge_program Y50) ->
(forall sys,reached QG.entry_call start Ysy sys ->Ych lean_rate Ysy sys YaiT Qbvo.system_builder_literal) ->
Ych lean_rate QG.entry_call start Ysy system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(Ycg Ysy x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ YaNq(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Ysy x system_list Gl)as E.
assert(Seed:Yfq lean_rate Ysy x(Ydb system_seed))by exact(Y38 _ _ _ _ _ _ _ Ybp9(Builder x Rx) (YdtP _ _ _ _ Rx _ _ Rows)).
pose proof(Ybkn lean_rate Ysy x[] (Yh7 system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Yatu lean_rate Ysy x[] (Yh7 system_list)system_rows Ysy system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjj YDV YDg ->YJF ->YaSb ->precise_builder ->YGj lean_rate Ysy system_flat.
Proof.
intros G Bl M B;refine(Yb9 _ _ _(YaI _ _(low_lists G Bl)(YaI _ _ M B))).
intros input ctxt s0 k((L & Rows) & Mg & Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.

Definition checked_small:N:=Eval vm_compute in YbSe(YaGd system_flat).
Definition tail_small:N:=Eval vm_compute in YbSe(YayX checked_small).
Lemma small_computed:YOa(YaGd system_flat)checked_small=true /\YOa(YayX checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+Qbmu.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+Qbmu.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjj YDV YDg ->YJF ->YaSb ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjj YDV YDg ->YJF ->YaSb ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D & Facts) & Sys).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(Ya65 _ _ _ _ _ Sys u r z j At Mu(Ydb7 _ u M B U P At)E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(Yd07 _ u M B U P At));lia.
Qed.
End QcQo.

Module Qdd8.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import Qcd3 Qlk QJ.
Import QcnN Qa3 Qnf Qd9 Qbe Qcr.
Import QbVh Q0W QbBs.
Import Qdx Qb3 Qay QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YI loop+(YI loop+price)*5719505.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:
mapped start ->Ycj root start body price ->
reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->
n<=5719505 ->YbV s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x /\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n /\n-j<=d).
assert(Base:I s 5719505)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=5719505)in Cap;lia]]]).
intros r t k Run Good W.
refine(YnI YI withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site & Nw & j & Iw & Bound & Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yasq x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End Qdd8.

Module Qb60.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaKs QcnO QbVh Qa3 Qnf Qd9 Qcr Qg6 QaGZ.
Import Qddf Qczm QaXp QcnU Qdx QM9 Qay.
Import Qdd8.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start wb s ->
Ya s(strlit "pl")pl ->YbO s bo arr pl rows n bs cell ->
Ycj wb s(Yh guestFn_create_ether)wd_credit_price ->
Ycj wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
YbV s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter & EndWork & FreshWork).
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).

rewrite wb_shape;unfold withdrawal_cost;apply Yze.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(YaVD start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).

destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as <-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in * end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yze _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End Qb60.

Module QcQp.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qb60.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Import Qddc Qczl Qdde QcnT QcnU Qb60.
Theorem withdrawal_phase:phase_ok Withdrawals Qb60.withdrawal_cost.
Proof.
change(Yjj wb withdrawal_cost).
refine(Yb9 _ _ _(YaI _ _
(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))
(YaI _ _(YaI _ _(Yd5u Ydh Yf7)(Yd5p Ydh Yf7))
(YaI _ _(withdrawal_create_price Ydh Yf7)(withdrawal_merge_price Ydh Yf7))))).
intros input ctxt s0 k(((D & Un) & Facts & Meter & Runs & _) & (Counts & Accounts) & Price & Merge)sys r t j Root Ms.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.

destruct(YcdJ input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold Ygu in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites0))as(U0 & P0).
destruct(Counts sys Root)as(Out & Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Ycj wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(Yb3F(set_clock k s0)x 0 M0 B U0 P0
(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl
(YyQ(YhN 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget r t j).
Qed.
End Facts.

Eval vm_compute in Qb60.withdrawal_cost.
End QcQp.

Module Qdd9.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QbvD QAT QnM QmQ QjV Qbuy QbPw QbQJ Qbvg Qb0v Qb0z QbEO Qb0A Qbhg QbVk QbLW QbVl QJv Q0K Qt9 Qa1 QJ Qgi Qgl QhM QkJ.
Open Scope N_scope.

Import QBz QbVm Qb6H Qb6I Qbop QE2 Qb6O Q6Z Q8b.
Import Qb6P QQI QbQP Qbmp QbkB Qa4S QbVf.
Import Qced QRR.
Import QcnX QRX.

Import QddK Qdd7.
Import QcQo Qb60 QcQp.
Definition Yfwl:=replaced Yd7G Transactions both_transactions_price.
Lemma YhNB:YHQ Yfwl.
Proof. exact(YBZ _ _ _ Yhu2(YhNI(YaUP YaTe YaXD)sharp_blob_price)). Qed.
Definition union_phases:=replaced(replaced(replaced Yfwl
SystemCall small_system)Requests QcQo.requests_price)Withdrawals Qb60.withdrawal_cost.
Lemma union_phases_ok:YHQ union_phases.
Proof.
refine(YBZ _ _ _ _(QcQp.withdrawal_phase Ydh Yf7)).
refine(YBZ _ _ _ _(QcQo.requests_phase(YaUP YaTe YaXD)sharp_blob_price Ydb9 precise_builder_ok)).
exact(YBZ _ _ _ YhNB(small_system_phase(YaUP YaTe YaXD)sharp_blob_price Ydb9 precise_builder_ok)).
Qed.
Definition union_quote:=Qbuy.clock_quote(YbDX(YbmP union_phases)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YT6 baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;exact(Yd8Y _ union_phases_ok). Qed.
Print lowered_bound.

Import List.
Import ListNotations.
Open Scope N_scope.
Definition YjKX(p:prices):=List.map(fun ph:phase=>(ph,p ph)) [Oversized;Main;Merkle;Attempt;Init;Header;Block;Transactions;PayloadTrie;SystemCall;Withdrawals;Requests;AccessList;AccessCheck;StateRoot].
Eval vm_compute in YjKX union_phases.

Eval vm_compute in(YbmP union_phases,both_iteration_flat,small_flat,small_entry,Qb0J.joint_frames_total,system_flat).
End Qdd9.

Module QbBy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.
Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.
Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.
Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.
Import QnP.
Import Q5m Qapy QaqI QI7.
Import QzT.
Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.
Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.
Import Qalt QdS.
Import list.
Import Qakc.
Open Scope N_scope.

Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.
Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.
Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.
Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.
Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.

Import Qa8X QMr QTg QgM Qgh.
Import Qbaj Qlt.
Import Qbbk QbcF.
Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.

Import QbBk QaRq QbEC QKS Qah QJ Qbbj.

Import Qyy QDB QE5 QaLB QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Import Qx1 Qco QfL Qav0 QbiV Qbfi Qa0E.
Import Qbms QaGL Quo QMy.
Import QbER Qa2n Qa1u Qmx QfJ Qcd QeE Qim QgP Qbd Qd0 Qag5 Qc4 QdJ Qh6.
Local Opaque evaluate Yi.
Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Definition sourceBase:N:=2701131776.
 
Lemma cell_place(a w:word 64)c k:w2n a+(k+1)*c<=18446744073709551616 ->w2n w<=k ->0<c ->c<=4096 ->w2n(a+w*n2w c)%w=w2n a+w2n w*c.
Proof.
intros B L Z C.
assert(M:w2n w*c<=k*c)by(apply N.mul_le_mono_r;exact L).
assert(E:w2n(w*n2w c)%w=w2n w*c).
{ unfold word_mul;rewrite w2n_n2w,(w2n_n2w c);change(dimword 64)with 18446744073709551616;rewrite(N.mod_small c)by lia;apply N.mod_small;pose proof(w2n_lt a);lia. }
unfold word_add;rewrite w2n_n2w,E;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YkVI {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns(o:word 64):
YxL s tab ks ns ord size stride cap pos next ->w2n next<=cap ->Ys5 s ns(n2w size*n2w 8)%w next owns ->w2n o<w2n pos ->
exists i v,memory s(Ye8 ord o)=panSem.Word i /\w2n i<=cap /\memory s(YbJ ns i(n2w 8))=panSem.Word v /\(w2n v<=cap \/owns v).
Proof.
intros(_ & root & live & tag & (Index & _) & Bound)Nx Rows Lt.
destruct Index as(_ & _ & _ & _ & _ & _ & _ & (Tree & _ & Le & _) & Order).
destruct(Order o Lt)as(i & Oi & Li);exists i.
destruct(memory s(YbJ ns i(n2w 8)))as[v]eqn:Vi;exists v.
split;[exact Oi|split;[exact(Le i Li)|split;[reflexivity|]]].
pose proof(Tree i Li)as((Tag & _) & _ & Kids).
destruct(classic(tag i=(n2w size*n2w 8)%w))as[Leaf|Inner].
- right;apply(Rows i v(Bound i Li));[rewrite <-Leaf;exact Tag|exact Vi].
- left;destruct(Kids Inner)as(l & h & (Fl & _) & _ & Ll & _).
assert(l=v)as <- by(unfold Yfa in Fl;rewrite Vi in Fl;injection Fl as Fl;exact(eq_sym Fl));exact(Le l Ll).
Qed.
Lemma Ybyu {F}(s:state 64 F)tab off a b:Yaj s tab off a ->Yaj s tab off b ->a=b.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as B;exact B. Qed.
 
Lemma account_names {F}(s:state 64 F)hp acc owns vals parts records:mapped s ->
YYY s hp acc owns vals ->Ym3 s hp acc 20 24 parts(fun _ ad=>records ad) ->
exists ns ord cap pos,Yaj s acc 24 pos /\Yaj s acc 40 ns /\Yaj s acc 48 ord /\w2n pos<=cap /\cap<100000000 /\
w2n acc+88<=w2n ns /\w2n ns+(cap+1)*32<=w2n ord /\w2n ord+(cap+1)*8<=w2n hp /\
YRO s hp acc 20 24 parts ns((cap+1)*32) /\YRO s hp acc 20 24 parts ord((cap+1)*8) /\
forall o,w2n o<w2n pos ->exists i v,memory s(Ye8 ord o)=panSem.Word i /\w2n i<=cap /\memory s(YbJ ns i(n2w 8))=panSem.Word v /\(w2n v<100000000 \/(vals v /\records v)).
Proof.
intros M Accs Index.
destruct(YezE s hp acc parts _ Index)as(ks & ns & ord & pos & cap & Lay & End & Min & Cap & Sep).
pose proof(YbJc _ _ _ _ _ _ _ _ _ M Lay)as(Small & _).
assert(Small2:cap<100000000)by(refine(N.le_lt_trans _ _ _ Small _);vm_compute;reflexivity);clear Small.
pose proof Lay as((TN & NO & _) & _ & _ & Ps & _ & _ & _ & _ & Sn & Sp & So).
exists ns,ord,cap,pos.
assert(Piece:forall b n,Ytq acc ks ns ord cap 24 b n ->YRO s hp acc 20 24 parts b n).
{ intros b n Seg;exists ks,ns,ord,pos,cap;exact(conj Lay(conj End(conj Min(conj Cap(conj Sep Seg))))). }
split;[exact Sp|split;[exact Sn|split;[exact So|split;[exact Ps|split;[exact Small2|split;[exact TN|split;[exact NO|split;[exact End|]]]]]]]].
split;[apply Piece;right;right;left;split;reflexivity|split;[apply Piece;right;right;right;split;reflexivity|]].
intros o Lt.
assert(Get:forall owns' vals',YHO s hp acc 20 24 owns' ->YgQ s acc(n2w 20*n2w 8)%w vals' ->
exists i v,memory s(Ye8 ord o)=panSem.Word i /\w2n i<=cap /\memory s(YbJ ns i(n2w 8))=panSem.Word v /\(w2n v<100000000 \/vals' v)).
{ intros owns' vals'(ks' & ns' & ord' & half & pos' & next & _ & Ready & Nx & _ & _ & _ & _ & _ & End')(nodes & nx & S40 & S64 & Rows).
pose proof Ready as((Lay' & Head) & _).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Sn' & Sp' & So').
pose proof(Head 64 next ltac:(auto))as Hn.
pose proof(Ybyu s acc 40 _ _ Sn' S40)as E1;pose proof(Ybyu s acc 64 _ _ Hn S64)as E2;subst nodes nx.
pose proof(Ybyu s acc 40 _ _ Sn' Sn)as E3;pose proof(Ybyu s acc 48 _ _ So' So)as E4;pose proof(Ybyu s acc 24 _ _ Sp' Sp)as E5;subst ns' ord' pos'.
pose proof(YbJc _ _ _ _ _ _ _ _ _ M Lay')as(Small & _).
assert(Small3:2*half<100000000)by(refine(N.le_lt_trans _ _ _ Small _);vm_compute;reflexivity);clear Small.
assert(Same:2*half=cap).
{ pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Q;rewrite Cap in Q.
assert(W:w2n(n2w cap:word 64)=w2n(n2w(2*half):word 64))by(exact(f_equal(fun x=>match x with panSem.Word a=>w2n a end)Q)).
rewrite !w2n_n2w in W;change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;lia. }
destruct(YkVI s acc ks' ns ord 20 24(2*half)pos next vals' o Ready(proj2 Nx)Rows Lt)as(i & v & Oi & Ii & Vi & Alt).
exists i,v;split;[exact Oi|split;[lia|split;[exact Vi|]]];destruct Alt as[A|A];[left;lia|right;exact A]. }
destruct Accs as[Empty|(H1 & T1)].
{ destruct Empty as(ks' & ns' & ord' & half & Lay' & _);pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Sp' & _).
pose proof(Ybyu s acc 24 _ _ Sp' Sp)as E;subst pos;change(w2n o<0)in Lt;lia. }
destruct Index as[Empty|(H2 & T2)].
{ destruct Empty as(ks' & ns' & ord' & half & Lay' & _);pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Sp' & _).
pose proof(Ybyu s acc 24 _ _ Sp' Sp)as E;subst pos;change(w2n o<0)in Lt;lia. }
destruct(Get _ _ H1 T1)as(i & v & Oi & Ii & Vi & A1);destruct(Get _ _ H2 T2)as(i2 & v2 & Oi2 & _ & Vi2 & A2).
rewrite Oi in Oi2;injection Oi2 as <-;rewrite Vi in Vi2;injection Vi2 as <-.
exists i,v;split;[exact Oi|split;[exact Ii|split;[exact Vi|]]].
destruct A1 as[A1|A1];[left;exact A1|destruct A2 as[A2|A2];[left;exact A2|right;split;[exact A1|exact(A2 s ltac:(intros b n a _ _;reflexivity))]]].
Qed.
 
Definition YgPl {F}(z:state 64 F)hp(ad:word 64):Prop:=exists r q,
Yj z ad 0=panSem.Word(Qar.Yv r) /\Yj z ad 8=panSem.Word(Qar.Yv q) /\
YaM z hp r /\Yas r=32 /\YaM z hp q /\Yas q=32.
Definition YcsV {F}(z:state 64 F)hp(tab:word 64):Prop:=exists ns ord pos,
Yaj z tab 24 pos /\Yaj z tab 40 ns /\Yaj z tab 48 ord /\
forall o,w2n o<w2n pos ->exists i v,memory z(Ye8 ord o)=panSem.Word i /\memory z(YbJ ns i(n2w 8))=panSem.Word v /\(w2n v<100000000 \/YgPl z hp v).
Section Exit.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Lemma YiBa z ad r:encoding s1 hp R out records zones z ->rows ad r ->records ad ->YgPl z hp ad.
Proof.
intros E Hr Rec.
pose proof(proj1(proj1(proj1(proj1 Rd)))ad r Hr)as(Cell & _ & (B32 & Row & _ & _) & _).
pose proof(proj2(proj2 Rd))as Reads.
destruct(read_total _ _ _ _ _ Reads ad r Hr)as(q & Hq).
pose proof(read_ready _ _ _ _ _ Reads ad q Hq)as(Q32 & Rq & _ & _).
pose proof(proj1(read_named _ _ _ _ _ Reads ad q Hq))as Cq.
assert(Keep:forall r0,YaM s1 hp r0 ->(forall c k,YV r0 c k ->away s1 R out records zones c k) ->YaM z hp r0).
{ intros r0 Row0 Aw;refine(Yed s1 z hp r0 Row0(Ybel s1 hp R out records zones M1 z E)(proj1(proj2 E))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones z c k a E(Aw c k Seg)(Yil s1 hp r0 c k Row0 Seg)C). }
assert(Fit:forall off,off+8<=40 ->Yj z ad off=Yj s1 ad off).
{ intros off Off.
assert(P:Yea s1 hp acc parts records zones ad 40)by(right;left;split;[exact Rec|reflexivity]).
refine(Ybtu s1 hp R out records zones z ad 40 off E(Ybin X Y s1 hp acc rows R out Q parts records zones Rd Wc ad 40 P)_ Off).
pose proof(proj1 Wc)as(_ & _ & _ & Bd & _ & Al);destruct(catalog_records _ _ _ _ _ Al ad Rec)as(b & n & Pb & L1 & L2);destruct(Bd b n Pb)as(_ & _ & B3);lia. }
exists r,q;rewrite(Fit 0)by lia;rewrite(Fit 8)by lia.
split;[unfold Yj;change(memory s1(ad+n2w 0)%w=panSem.Word(Qar.Yv r));rewrite(proj1 WORD_ADD_0);exact Cell|split;[exact Cq|]].
split;[exact(Keep r Row(fun c k=>Ycz0 X Y s1 hp acc rows R out Q parts records zones Rd Wc ad r c k Hr))|split;[exact B32|]].
split;[exact(Keep q Rq(fun c k=>YeWF X Y s1 hp acc rows R out Q parts records zones Rd Wc ad q c k Hq))|exact Q32].
Qed.
Theorem YiA8 z:encoding s1 hp R out records zones z ->YcsV z hp acc.
Proof.
intros E.
pose proof(proj1(proj2 Rd))as(_ & _ & Accs);pose proof(proj1 Wc)as(_ & _ & _ & _ & Index & _).
destruct(account_names s1 hp acc _ _ parts records M1 Accs Index)as(ns & ord & cap & pos & (Dp & Sp) & (Dn & Sn) & (Do & So) & Ps & Small & TN & NO & End & Pn & Po & Each).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
pose proof(Ybel s1 hp R out records zones M1 z E)as Dom.
assert(Kept:forall c k a,YRO s1 hp acc 20 24 parts c k ->w2n c+k<=w2n hp ->YA c k a ->memory z a=memory s1 a).
{ intros c k a P Le C;exact(kept_region s1 hp R out records zones z c k a E(Ybin X Y s1 hp acc rows R out Q parts records zones Rd Wc c k(or_introl P))Le C). }
assert(Hd:forall off,off+8<=88 ->Yj z acc off=Yj s1 acc off).
{ intros off Off;refine(Ybtu s1 hp R out records zones z acc 88 off E(Ybin X Y s1 hp acc rows R out Q parts records zones Rd Wc acc 88(or_introl(YezH s1 hp acc parts _ Index)))_ Off);lia. }
exists ns,ord,pos;unfold Yaj;rewrite Dom,!Hd by lia.
split;[exact(conj Dp Sp)|split;[exact(conj Dn Sn)|split;[exact(conj Do So)|]]].
intros o Lt;destruct(Each o Lt)as(i & v & Oi & Ii & Vi & Alt);exists i,v.
rewrite(Kept ord((cap+1)*8)(Ye8 ord o)Po End).
2:{ unfold YA,Ye8;rewrite(cell_place ord o 8 cap)by lia;lia. }
rewrite(Kept ns((cap+1)*32)(YbJ ns i(n2w 8))Pn ltac:(lia)).
2:{ unfold YA,YbJ.
assert(Ei:w2n(i*n2w 32+n2w 8)%w=w2n i*32+8).
{ rewrite <-(N.add_comm 8);transitivity(w2n(n2w 8+i*n2w 32)%w);[f_equal;apply WORD_ADD_COMM|exact(cell_place(n2w 8)i 32 cap ltac:(change(w2n(n2w 8:word 64))with 8;lia)Ii eq_refl ltac:(lia))]. }
unfold word_add at 1 3;rewrite !w2n_n2w,Ei;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
split;[exact Oi|split;[exact Vi|]].
destruct Alt as[A|((r & Hr) & Rec)];[left;exact A|right;exact(YiBa z v r E Hr Rec)].
Qed.
End Exit.
End QbBy.
