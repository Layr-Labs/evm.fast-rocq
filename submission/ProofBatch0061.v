From Candidate Require Import ProofBatch0059 ProofBatch0004 ProofBatch0006 ProofBatch0009 ProofBatch0013 ProofBatch0000 ProofBatch0023 ProofBatch0014 ProofBatch0030 ProofBatch0015 ProofBatch0005 ProofBatch0051 ProofBatch0024 ProofBatch0018 ProofBatch0016 ProofBatch0052 ProofBatch0026 ProofBatch0022 ProofBatch0060 ProofBatch0044 ProofBatch0049 ProofBatch0050 ProofBatch0047 ProofBatch0034 ProofBatch0035 ProofBatch0001 ProofBatch0029 ProofBatch0053 ProofBatch0040 ProofBatch0042 ProofBatch0038 ProofBatch0019 ProofBatch0008 ProofBatch0007 ProofBatch0011 ProofBatch0003 ProofBatch0043 ProofBatch0046 ProofBatch0036 ProofBatch0037 ProofBatch0010 ProofBatch0028 ProofBatch0017 ProofBatch0031 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0039 ProofBatch0012 ProofBatch0045 ProofBatch0054 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0041 ProofBatch0048 ProofBatch0027 ProofBatch0058.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module QcDM.
Import Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
Import QaOx QaNh Qcq4 QcgP QbWT QG QcB Qf6 QeF QcF QaS Qan Qad Qaf Qfl QfH Qaa Qaj Qau QdB QaNP Qa2U Qmb QbyX.
Import SourceSemantics.
Import Qcq3 Qb8U QbWU Qb8V QcDK.
Import QcDL Qbc6 QcVF Qah QeY QaM.
Import Qaz.
Theorem YhRy input ctxt s0 k block site caller args pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
lreach Yjd block site caller ->YJ site(strlit "build_mpt_indexed")args ->
Ya caller(strlit "pl")pl0 ->FLOOKUP(globals caller)YU0=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs /\ w2n bs+80<=w2n arr0 /\w2n(YE bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(Yac _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeV3 start block M At)as(before & A & Edge).
destruct(Yc3R start before(proj1 M)A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(Ye1w input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)YU0=FLOOKUP(globals rows)YU0)
by(exact(YerP en rows caller h fin ret site(YN _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(Yduq input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YgWJ input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(Yduq input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in *;rewrite(YfVt _ resumed before(YN _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(YfVk before block si(YN _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YeeS block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold Ya in L,Local;rewrite L in Local;injection Local as <-.
rewrite Ptr,Addr in Published;injection Published as <-.
destruct(YkO3 input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs & Record & Before & After).
exists bs;split;[|exact(conj Before After)].
destruct(Yam _ _(proj1 QeY.block_pointer_after_init)constructor_tail resumed _ before(YN _ _(proj1 M)_ _ Resume)eq_refl To)as(_ & Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End QcDM.

Module QaTI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Definition YbSD {F}(start:state 64 F):=forall block t s site caller args bo pl arr n mark,
reached QG.entry_call start Yjd block ->lreach Yjd block site caller ->reached Yjd block YaW t ->
caller_path(YuD(strlit "txroot"))tx_root_allocation s YaW t ->lreach tx_root_allocation s site caller ->
YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error YZl 2 ->
Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)YU0=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaG(w2n bo+88)(globals t) ->
w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(Yaaf pl arr mark n)mark ->
holds(Yaaf pl arr mark n)(memory t) ->holds(Yaaf pl arr mark n)(memory s).
Theorem Ya31 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ycmq start ->YbSD start ->Yajx start.
Proof.
intros D start Sites Values Prefix.
apply(YiFw input ctxt s0 k D Sites Values).
intros block site caller args ls At Path Here Enter Which.
apply(YiFR input ctxt s0 k block site caller args ls D Sites At Path Here Which Enter).
intros t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held.
destruct(YBI(YuD(strlit "txroot"))(strlit "build_mpt_indexed")YaW tx_root_allocation t caller site args eq_refl Tail Here)as(s & Cut & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Cut))as Step.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ At Reach)as AtT;pose proof(Yn _ _ _ _ _ _ AtT Step)as AtS.
destruct(YktV start s caller site args Cs AtS Rest Here Which)as(owner & Owner & Local).
destruct(YlEt t s(w2n bo+88) (YN _ _ Cs _ _ AtT)Floor Step)as(hp & H & Low & Cap).
pose proof(Prefix block t s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held)as F0.
destruct(YhQN input ctxt s0 k block site caller args pl D Sites At Path Here Pl)as(Front & Key).
apply(YiFz input ctxt s0 k owner s site caller args hp(Yaaf pl arr mark n)
D Sites Values Owner Local Rest Here Which H Cap);[|exact F0].
intros a Cell;destruct(YlNJ start pl arr mark n Front Key Fits Room a Cell)as(F & K & Old).
split;[exact F|split;[exact K|lia]].
Qed.
End QaTI.

Module QcVG.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.

Import QaeE QadN Qafq.
Import Q53 Qaks.
Import QaL Q38.
Import QcgD Qm6.
Theorem YjSg {F}(s t:state 64 F)tx hp fp sp a:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(YIB,s)=(None,t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YIB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as <-;exists hp;auto 8 using N.le_refl. }
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YcWj _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YP _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(Yd6S bound last _ _ _ _ Mb Pm O Tb Fit Body)
as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Grow & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(Ygcd bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.
End QcVG.

Module Qb8Y.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.

Import QaeE QadN Qafq.
Import Q53 Qaks.
Import QaL Q38.
Import QcgD Qm6.
Import QcVG QbR0 QaP.
Lemma Yd51 {F}(s t:state 64 F)key(tag:word 64)body:
evaluate(If(Cmp asm.Equal(Var Local key)(Const tag))body Skip,s)=(None,t) ->
Ya s key tag \/t=s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)key)as[[[w]| |]|]eqn:K;try discriminate E.
destruct(classical_dec(w=tag))as[->|Diff];[left;exact K|right].
cbn[ValWord asm.word_cmp]in E;destruct(bool_decide(w=tag))eqn:Eq in E;[apply bool_decide_spec in Eq;contradiction|].
change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
Lemma Yfvo {F}(s t:state 64 F)auth tx a hp fp sp:
mapped s ->Ya s(strlit "tx")tx ->YaL s hp fp sp ->YbK hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate((if auth:bool then Y9p else YY5),s)=(None,t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,i<400 ->a<>(tx+n2w i)%w)by(intros;apply Ydjs;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
destruct auth.
- destruct(Yd51 s t(strlit "t")(n2w 4)YdEa Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcH3 s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(Yd51 s t(strlit "t")(n2w 3)(match YY5 with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcI3 s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YinU {F}(s t:state 64 F)tx hp fp sp a rv:
mapped s ->Ya s(strlit "tx")tx ->YaL s hp fp sp ->YbK hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq YIB after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaB YIB after_access s t rv eq_refl Run)as(u & Acc & Rest).
destruct(YjSg s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1 & P1 & O1 & G1 & E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YIB eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YP _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaB YY5(Seq Y9p Ya9D)u t rv eq_refl Rest)as(v & Blob & R2).
destruct(Yfvo u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YY5 eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YP _ u v _ Blob Mu)as Mv.
destruct(YaB Y9p Ya9D v t rv eq_refl R2)as(z & Auth & Sign).
destruct(Yfvo v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")Y9p eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(Yby8 z t tx rv a ltac:(intros;apply Ydjs;[pose proof(w2n_lt hp);lia|exact Low|lia]) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End Qb8Y.

Module QcDN.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb QbR1 Qb8Y Qci.
Import alignment.
Lemma YfLZ {F} mark target(u s:state 64 F)p tx hp fp sp a:
caller_path mark target u p s -> @YalF F(before_mark mark p) ->mapped s ->
YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx -> aligned 3 tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx Al Fit Low;destruct(YfW _ _ _ _ _ Path)as(z & Run & Same).
rewrite <-(f_equal fst Same:memory z=memory u);exact(proj2(Check _ _ _ _ _ _ M P O Tx Al Fit Run)a Low).
Qed.
Example decoder_before_alloc_check:Ylk no_reads(before_mark(Yfy "tx")YDz)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkPM {F}(s t:state 64 F)base frame scratch cell rv:
mapped s ->YaL s base frame scratch ->YbK base frame scratch ->
w2n cell+8<=w2n base ->evaluate(YDz,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M Pin Oin Low E;assert(Arenas:Y7 s)by(exists base,frame,scratch;auto);destruct decoder_prefix_checks as(First & Second & Third & Heap2 & Heap3).
destruct(YgP _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a & z & Path1 & R1 & _ & Bind1).
destruct(YrI _ _ _ _ _ Path1 _ _ Bind1)as(end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(Ybcd _ _ _ _ _ _(@YbFm F)Path1 First M Arenas)as(tx & fp & sp & P & O).
assert(Ma:mapped a)by(split;[rewrite(YlG _ _ _ _ R1);apply M|rewrite(YbN _ _ _ _ R1);apply M]).
destruct(YAU _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn[OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ma)in L.
destruct(YAB _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> & Room & P1 & O1 & CleanAlloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in * end.
assert(M1:mapped first)by exact(YP _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgP _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b & z2 & Path2 & Rb & Slots & Bind2).
assert(Mb:mapped b)by(split;[rewrite(YlG _ _ _ _ Rb);apply M|rewrite(YbN _ _ _ _ Rb);apply M]).
destruct(Ybcd _ _ _ _ _ _(@YbFm F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h & f & sp' & Pb & Ob).
pose proof(YbMj _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yaa tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YazW(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n & -> & _ & SliceRoom & P2 & O2 & CleanSlice & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in * end.
assert(M2:mapped second)by exact(YP _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(YgP _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre & last & Path3 & R & Slots3 & End).
destruct(Ybcd _ _ _ _ _ _(@YbFm F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp & ff & ss & P3 & O3).
pose proof(YbMj _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yaa h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
destruct(YaB YIB after_access pre last rv eq_refl End)as(post & Arm & Rest).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(YrI _ _ _ _ _ Path2 _ _ Bind2)as(e2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(YrI _ _ _ _ _ Path3 _ _ End)as(e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Bind1)as(vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind2)as(args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in End';rewrite Body in End';injection End' as <-.
destruct(YfW _ _ _ _ _ Path1)as(zero & Run0 & Same0).
pose proof(Yf6 _(@YgZ F)_ decoder_before_alloc_check _ _ _(proj1 M)Run0)as SameStart.
pose proof(eq_trans(eq_sym Same0)SameStart)as PreAlloc.
assert(Base:tx=base)by(pose proof(proj1 P)as H;rewrite(f_equal snd PreAlloc:globals a=globals s)in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;pose proof(proj1 Pin)as J;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in J;rewrite J in H;injection H;auto).
assert(LowTx:w2n cell+8<=w2n tx)by(now rewrite Base).
assert(Al:aligned 3 tx)by(unfold YbK in O;tauto).
assert(Bound:w2n tx+400<=w2n h)by(change(w2n(n2w 400:word 64))with 400 in Room;rewrite Hh;exact Room).
assert(T2:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
change(w2n(n2w 400:word 64))with 400 in Room.
pose proof(YfLZ _ _ _ _ _ _ _ _ _ cell Path2(@YfCM F)M1 P1 O1 T1 Al Room LowTx)as Header.
pose proof(YfLZ _ _ _ _ _ _ _ _ _ cell Path3(@YfCL F)M2 P2 O2 T2 Al ltac:(eapply N.le_trans;[exact Bound|];eapply N.le_trans;[|exact SliceRoom];lia)LowTx)as Fields.
pose proof(YinU _ _ _ _ _ _ cell _ Mp Tp P3 O3 Before LowTx End)as Suffix.
rewrite(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last),Suffix,Fields.
change(memory mid cell=memory s cell).
rewrite(proj2(proj2 CleanSlice)cell ltac:(lia));change(memory b cell=memory s cell);rewrite Header.
change(memory allocated cell=memory s cell);rewrite CleanAlloc;exact(f_equal(fun g=>fst g cell)PreAlloc).
Qed.
Theorem YfeR {F}(s t:state 64 F)hp fp sp a rv:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
w2n a+8<=w2n hp ->evaluate(Ypd,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M P O Low Run.
destruct(YhiS s t rv M Run)as(en & last & Body & Me & Enter & Exit).
assert(Pe:YaL en hp fp sp)by(unfold YaL;rewrite(f_equal snd Enter:globals en=globals s);exact P).
rewrite(f_equal fst Exit:memory t=memory last),(YkPM en last hp fp sp a rv Me Pe O Low Body).
exact(f_equal(fun g=>fst g a)Enter).
Qed.
End QcDN.

Module QbfL.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDN Qmb.
Local Definition YcEp(p:prog 64):=match p with
|Dec tx _(Const _) (Dec rc _(Const _)_)=>bool_decide(tx=strlit "tx" /\rc=strlit "rc")
|_=>false end.
Local Example tx_decode_exclusions:
forallb(YaE YcEp YlE)(functions guestAst)=true /\
forallb(YaE YcEp Yjl)(functions guestAst)=true /\
forallb(YaE YcEp Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgLt input ctxt s0 k root b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YBT root=true ->Ygw start ->reached QG.entry_call start root b ->
YaG low(globals b) ->reached root b(Yh guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(Yh guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Tracks Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YhG _ M Base(YhK _(proj1 M)Sites))as(Prior & Saved).
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct tx_decode_exclusions as(A & I & W).
assert(Arenas:Y7 s).
{ refine(YkX YcEp start s(Yh guestFn_decode_transaction)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(Yo8 YcEp root b s(Yh guestFn_decode_transaction)low W C
Tracks Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(Yo s hp)in H;unfold Yo in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
exact(YfeR s t mark fp sp a ret(path_mapped _ _ _ _ M R)Ptr O ltac:(lia)Run).
Qed.
Theorem YhHN input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YaW b ->
YaG low(globals b) ->reached YaW b(Yh guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(Yh guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start;exact(YgLt input ctxt s0 k YaW b s t low frame ret D ProofBatch0060.Qa2V.beacon_tracks_floor).
Qed.
End QbfL.

Module Q5s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Import QNy QcDM QaTI Qah QeY Qei.
Import QbfL.
Definition Yca2 f:=Ye7g f && negb(bool_decide(f=strlit "decode_transaction")).
End Q5s.

Module QPX.
Import QaH Qay.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb0 Qbl Qd3 Qdz QU Qa5 QN QT Qae Qc2.
Open Scope N_scope.
Import Q2j QA4 QJ QeF.
Definition YMt {F}(s:state 64 F)tx rc mark i:=
Yod s tx mark i /\Yod s rc mark i.
End QPX.

Module QcVH.
Import QbN.
Import Qaf.
Import Qc2.
Import extra.
Import Qc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QaNQ QM2 QcqE Qb8E Q53 Qm6 QsL ProtectedGlobal Qa2 QaP QQ.
Import QaC Qb0 Qay QaH Qaa.
Import QbR8 Qio QN8.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
QJ.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QcVH.

Module QbWY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import Qb0 QcVH QPX.
Theorem Ygdv {F}(s t:state 64 F)low:let p:=Qb0.Yd1 in
code s=Yi ->YaG low(globals s) ->
evaluate(p,s)=(None,t) ->YaG low(globals t).
Proof.
intros p C Init E.
assert(Marks:YjK[]p=true)by reflexivity.
assert(Pure:YhO p=true)by reflexivity.
assert(No:excludes_site YlV Yl9 p=true)by reflexivity.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:Yao0 p s low 0).
{ apply(YaMc p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YadY p s lower(Ykk low)C(Y1P p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YaX7 p s 0(Ykk low)C(Y1P p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.

Lemma YlzV {F}(s t:state 64 F)ds js low:
block_transactions s t ds js ->code s=Yi ->YaG low(globals s) ->YaG low(globals t).
Proof.
intros Trace;induction Trace;intros C Floor;[exact Floor|].
apply IHTrace;[change(code u=Yi);rewrite(evaluate_code_invariant _ _ _ _ H0);exact C|].
exact(Ygdv(dec_clock s)u low C Floor H0).
Qed.
End QbWY.

Module Qbc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad QbR Ql7 Qb0 Qas7 Qab QaZ Qbz QA4 QaF QaJ QU Qak Qa2 QY Qc2 QhD.
Import QJF.
Theorem Yd17 {F}(start u:state 64 F)lower:mapped start -> base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yth u ->lower<=clock u ->
exists bo array n top,Ya u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\Yj u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(YFE n)<=w2n top /\Yo u top /\w2n top<=w2n Yy /\array=Yaa bo(n2w 88).
Proof.
intros M B Stand Pair Site Time.
destruct(Ye9 _ _ _ _ start u block_array_path(proj1 M)Site)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
assert(PriorTime:lower<=clock s).
{ pose proof(YA8 _ _ _ _ Ea)as A;pose proof(YA8 _ _ _ _ Eb)as B1;pose proof(YA8 _ _ _ _ Ec)as C1;pose proof(YA8 _ _ _ _ Ed)as D1;lia. }
assert(Arenas:Y7 s).
{ refine(YkX Yid start s Yaq lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin PriorTime).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtI,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(YpV,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a)by(apply(Ybpg a b bo(proj1(YP _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yaa bo(n2w 88)));lia|exact Clear]).
set(array:=Yaa bo(n2w 88))in *.
assert(Pb:YaL b array fp sp)by(unfold YaL;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Clear(YP _ _ _ _ Alloc Ms))).
destruct(YoS[seq_second]YbCm _ _ _ _ _ Yth b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(YaUe b vs Args)as(n & Ntx & ->);set(top:=Yaa array(YFE n)).
rewrite(proj1 Mb)in L;destruct(YAB _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa2.Ybw(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in *.
assert(Wrote:evaluate(Yfgi,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbE bound d _(loc "txs")_ array(Ydy bound _ _ 24 Gb)V Wrote)as(D & Value & _).
destruct(Ybi _ _ _ _ Wrote)as(Ld & Gd).
exists bo,array,n,top;split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yo;rewrite Gd;exact(proj1 Pm)|split;[exact(proj1(proj2 Om))|reflexivity]]]]]]].
Qed.
End Qbc7.

Module QaS2.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh QY QZ Qah QaJ QaF Qak Qbd.
Definition YaLK(receipt:bool):N:=if receipt then 72 else 40.
Definition YgHU receipt:=Store(Yfl(strlit "bo")(YaLK receipt))(Var Local(YbbM receipt)).
Definition YetU(p:prog 64):=match p with DecCall _ _ _ _(Seq w _) => Some w |_=>None end.
Example vector_publication_syntax:forall receipt,
map YetU(YeS(YaFO receipt)QG.entry_call)=[Some(YgHU receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,
let mark:=YaFO receipt in
let site:=DecCall(YbbM receipt)One(strlit "lst_new")Ya2s tail in
forallb(cut_entry Yid mark Yvo)(functions guestAst)=true /\
Ye0 Yid mark Yvo QG.entry_call=true /\
Ye0 Yid mark Yvo site=false /\
forallb(YaE mark Qct.writer_family)(functions guestAst)=true /\
excludes_site mark Qct.writer_family YtI=true /\
forallb(YaE mark YMV)(functions guestAst)=true /\excludes_site mark YMV YpV=true /\
mark Yaq=false /\mark(Seq YpV YrY)=false /\mark site=true.
Proof. intros[]tail;vm_compute;repeat split;reflexivity. Qed.
Definition Yfho(p:prog 64):=match p with DecCall _ _ _ _(Seq _ q)=>Some q|_=>None end.
Definition Yd35 receipt:=match YeS(YaFO receipt)QG.entry_call with
|p::_=>match Yfho p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map Yfho(YeS(YaFO receipt)QG.entry_call)=[Some(Yd35 receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque Yd35 guestAst Yi Ybe YeS.
Import QaS.
Theorem YiT3 {F} receipt(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybe en ->lower<=clock en ->
exists rest t bo l data hp,rest=Yd35 receipt /\
reached QG.entry_call start rest t /\reached rest t Ybe en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaG(w2n data+128)(globals t) /\
Yj t bo(YaLK receipt)=panSem.Word l /\YfF t l data 0 16 /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n Yy /\Yo en hp /\data=Yaa l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(Yjbf receipt start en lower M Base Prior Saved Visit Time)
as(tail & s & ret & l & data & hp & Seen & Run & Ptr & Root & Words & Header & Room & Heap & Path).
set(caller:=set_var(YbbM receipt)(ValWord l)(set_locals(locals s)ret))in *.
assert(Ts:lower<=clock s).
{ pose proof(YaH _ _ _ _ Path)as P;change(clock en<=clock ret)in P;
pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(YaTy _ _ start s lower(vector_observer_checked receipt tail)M Base Prior Saved Seen Ts)
as(bo & h & Bo & H & Old).
unfold Yo in Ptr;rewrite Ptr in H;injection H as <-.
assert(C:=YN _ _(proj1 M)_ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));
rewrite(Yao _ _(proj1 block_output_name_checked) (Yh guestFn_lst_new,YbsU s)C eq_refl _ _ Run);exact Bo. }
assert(Mark:YaFO receipt(DecCall(YbbM receipt)One(strlit "lst_new")Ya2s tail)=true)
by(destruct receipt;reflexivity).
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Mark)as Member.
pose proof(in_map Yfho _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map YetU)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn[YetU]in Eq;injection Eq as <-.
pose proof(YN _ _(proj1 M)_ _ Root)as Cc.
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & t & Edge & Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
assert(No:excludes_site Y52 Qct.writer_family(YgHU receipt)=true)by(destruct receipt;reflexivity).
pose proof(YaT _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(YbE caller t(Yfl(strlit "bo")(YaLK receipt))(Var Local(YbbM receipt))
_ l(Ydy _ _ _ _ Bc)(YaS _ _ _)H4)as(_ & Cell & Keep).
assert(Canonical:data=Yaa l(n2w 24)).
{ destruct(Yex7(YbsU s)ret l(ValWord l)C Ptr(proj2 Old)Run)as(cap & _ & _ & _ & W & _).
destruct Words as(W0 & _);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(Ybi _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:YaG(w2n data+128)(globals ret)).
{ destruct(YaV0(YbsU s)ret l(ValWord l)C Ptr(proj2 Old)Run)
as(esz & cap & Esz & Cap & Next & Space & _ & _ & W & _).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-.
destruct Words as(W0 & _);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:YaLK receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0 & W8 & W16);unfold YfF,Yj in *.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;
rewrite !Yq in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaS2.

Module Qaw1.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Import QFT QagF QaS QaL Qaa QaB Qc7 QZ QaJ.
Local Opaque guestAst Yi Ybe.
Definition YaFg:=YbD5 "bal_init" YrY.
Definition YbNl {F}(s:state 64 F)bo arr:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaG(w2n bo+88)(globals s) /\
Yj s bo 32=panSem.Word arr.
Definition Ycx5 p:=forall F(s en:state 64 F)bo arr,
mapped s ->YbNl s bo arr ->reached p s Ybe en ->
exists t,reached p s YaFg t /\reached YaFg t Ybe en /\YbNl t bo arr.
Lemma Yky5:Ycx5 YaFg.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma Yky6 off e q:32<off<88 ->Ycx5 q ->
Ycx5(Seq(Store(Yfl(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M(Bo & Floor & Cell)Path.
destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Yes).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(YaT _ _ Ex _ _ _ _(proj1 M)
(eq_refl:excludes_site Y52 Qct.writer_family(Store(Yfl(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(Ybi _ _ _ _ W))as G;
pose proof(Ysh s u(Yfl(strlit "bo")off)e _(w2n bo+off)M(Ydy s _ _ _ Bo))as Keep;
pose proof(YP _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h & H & Bounds);pose proof(w2n_lt h);lia).
assert(Ready:YbNl u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold Yj in *.
rewrite Keep;try assumption;rewrite Yq by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t & A & Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma YgOM k key sh args q:
Ydy8(YNN k)=true ->Ycx5 q ->
Ycx5(DecCall key sh(YNN k)args q).
Proof.
intros A Next F s en bo arr M(Bo & Floor & Cell)Path.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ Ex _ _ _ _ _ _(proj1 M)H A)as No end.
pose proof(YaT _ _ Ex _ _ _ _(Ye5 _ _ _ _(proj1 M)Edge)No Tail);congruence.
- set(frame:=Yij(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite Yq;[lia|destruct Floor as(h & _ & Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>
destruct(YaFL k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' & Cell');
pose proof(YP _ _ _ _ W M)as Mu;
pose proof(Yzm _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)H ltac:(destruct k;reflexivity))as Allowed;
pose proof(Yao _ _(proj1 block_output_name_checked) (pr,st) (proj1 M)Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:YbNl caller bo arr)
by(split;[cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t & At & Rest)end.
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem Ykyd:Ycx5 Y0F.
Proof.
repeat first[apply Yky5|apply Yky6;[cbn;lia|]|
apply(YgOM BlockAllocate);[reflexivity|]|apply(YgOM BlockList);[reflexivity|]].
Qed.
Import QaS2.
Definition Yhzj:=match Y0F with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YeUi {F}(start t en:state 64 F)lower bo arr:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Y0F t ->reached Y0F t Ybe en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->Yj t bo 32=panSem.Word arr ->
exists ready,reached QG.entry_call start YaFg ready /\reached YaFg ready Ybe en /\
YbNl ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(YaTy _ _ start t lower(vector_observer_checked false Yhzj)
M B Prior Saved Root ltac:(pose proof(YaH _ _ _ _ Path);lia))as(b & hp & Name & Heap & Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mt)
(eq_refl:keeps_key(strlit "bo")YnH Y0F=true)Path))as Same.
rewrite Same,Name in Bo;injection Bo as <-.
assert(Ready:YbNl t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(Ykyd F t en b arr Mt Ready Path)as(z & At & Rest).
exists z;split;[eapply Yn;eassumption|exact Rest].
Qed.
End Qaw1.

Module Qqh.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Import QFT QagF QaS QaL Qaa QaB Qc7 QZ QaJ.
Local Opaque guestAst Yi Ybe.
Import Qaw1 Qdy Qag Qav QaC Qkr.
Definition YkD:=YbD5 "process_unchecked_system_transaction" YaFg.
Definition YcaM:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:
YaFg=Seq YcaM(Seq Skip YkD) /\
forallb(YaE Y52 builder_family)(functions guestAst)=true /\
excludes_site Y52 builder_family YcaM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Y7M {F}(s:state 64 F)bo low frame:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\YaG low(globals s) /\holds frame(memory s).
Lemma Ykyv {F} k key args(s t:state 64 F)bo low frame:
(forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->Y7M s bo low frame ->
evaluate(panLang.Call(Some(Some(Global,key),None))(YNN k)args,s)=(None,t) ->Y7M t bo low frame.
Proof.
intros Owned Nb Nh M(Bo & Floor & Cell)Exec;rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(YNN k)vs)as[[pc[ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as <-.
assert(C:QJ.entry_call s(YNN k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YaFL k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp & Heap & Room) & Kept).
pose proof(Yzm _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)C ltac:(destruct k;reflexivity))as Ok.
pose proof(Yao _ _(proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M)Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn[set_kvar set_global set_globals set_locals globals];
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition Ydk1(p:prog 64):=forall F(s t:state 64 F)bo low frame ret,
(forall x,cells frame x ->w2n x+8<=low) ->mapped s ->Y7M s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Y7M t bo low frame.
Lemma Yfx0 k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->Ydk1 q ->
Ydk1(Seq(panLang.Call(Some(Some(Global,key),None))(YNN k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(YaB(panLang.Call(Some(Some(Global,key),None))(YNN k)args)q s t ret eq_refl R)as(u & W & Tail).
exact(More F u t bo low frame ret Owned(YP _ _ _ _ W M)(Ykyv k key args s u bo low frame Owned Nb Nh M L W)Tail).
Qed.
Lemma YhQU:Ydk1(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M(B & (hp & H & Room) & W)E.
destruct(YaB(Assign Global(strlit "bal_index")(Const(n2w 0)))_ s t ret eq_refl E)as(u & Put & R).
rewrite evaluate_eqn in Put;cbn[evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as <-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _ <-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn[set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YeeM:Ydk1(Yh guestFn_bal_init).
Proof.
repeat first[apply YhQU|apply(Yfx0 BlockHashTable);[discriminate|discriminate|]|
apply(Yfx0 BlockAllocate);[discriminate|discriminate|]].
Qed.


Theorem YgGM {F}(start z en:state 64 F)bo low frame:
(forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached QG.entry_call start YaFg z ->reached YaFg z Ybe en ->
Y7M z bo low frame ->exists t,reached QG.entry_call start YkD t /\reached YkD t Ybe en /\
Y7M t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax & Ex & No).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(YaT _ _ Ex _ _ _ _(proj1 Mz)No Tail);congruence. }
match goal with W:evaluate(YcaM,_)=(None,?st) |- _=>pose proof(YP _ _ _ _ W Mz)as Mt;
assert(Rt:Y7M st bo low frame)end.
{ match goal with W:evaluate(YcaM,_)=(None,_)|-_=>destruct(YbI _ _ _ _ _ W Logic.I)
as(vs & pc & ls & rt & rv & mid & _ & L & Run & _ & ->)end.
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YeeM F(set_locals ls(dec_clock z))mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached QG.entry_call start(Seq Skip YkD)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(Ya5 _ _ _ _ Tail)as[(E & _)|(q & u & Step & Last)].
{ pose proof(f_equal Y52 E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(YaT _ _ Ex _ _ _ _(proj1 Mt)(eq_refl:excludes_site Y52 builder_family Skip=true)Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as <- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem YeXy {F}(start z en:state 64 F)bo arr:
mapped start ->reached QG.entry_call start YaFg z ->reached YaFg z Ybe en ->
YbNl z bo arr ->exists t,reached QG.entry_call start YkD t /\reached YkD t Ybe en /\
YbNl t bo arr.
Proof.
intros M R Path Ready;apply(YgGM start z en bo(w2n bo+88)(Yij(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_ & (h & _ & S) & _);rewrite Yq;pose proof(w2n_lt h);lia.
Qed.
End Qqh.

Module QJp.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition YbV1(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>off a && off b
|While _ _=>false
|Dec _ _ _ b=>off b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f && off b
|Call _ f _=>outside f|_=>true end.
Definition Yc9H(p:prog 64):bool:=match p with
|Seq a b=>off a ||off b
|While _ b=>off p
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f ||off b
|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then YbV1 p else Yc9H p.
Hypothesis closed:forallb(YaE mark outside)(functions guestAst)=true.
Local Opaque guestAst Yi evaluate.
Lemma YdHF {F} p(s:state 64 F)q t:code s=Yi ->YbV1 p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[YbV1]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(Yeh mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];cbn[YbV1]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(Yeh mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma Yfy4 {F}(s:state 64 F)f args a x rt b y sh:
QJ.entry_call s f args a x rt ->QJ.entry_call s f args b y sh ->a=b /\ x=y.
Proof. intros(v & V & L & _)(w & W & R & _);rewrite V in W;injection W as <-;rewrite L in R;now injection R. Qed.
Lemma Yjvc {F} p(s:state 64 F)q t r u:
code s=Yi ->Yc9H p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r /\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[Yc9H]in Safe;intros Q R;
try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
first[constr_eq E G;fail 1|destruct(Yfy4 _ _ _ _ _ _ _ _ _ E G)as[? ?];subst]end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:QJ.entry_call _ _ _ ?b _ _,No:off ?b=false |- _=>pose proof(Yeh mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1: rewrite H in H6;injection H6 as <-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:QJ.entry_call _ _ _ ?b _ _,N:off ?b=false |- _=>assert(X:off b=true)by(eapply Yeh;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End QJp.

Module QOd.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QG Qdm Qb2 Qbk.
Definition YLb(p:prog 64):=match p with
| Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Definition YWg:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:
forallb(YaE YLb YWg)(functions guestAst)=true /\
YeS(fun p=>negb(separated YLb YWg p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End QOd.

Module Qa6H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad QbR Ql7 Qb0 Qas7 Qab QaZ Qbz QA4 QaF QaJ QU Qak Qa2 QY Qc2 QhD.
Import QJF.
Import Qqh Qaw1 QOd QagF QaL QaS Qc7 Qd5 Qbu Qah QgF Qbd QaY QZ Qdb.
Definition YcpS(p:prog 64):=forall F(s first:state 64 F)bo frame,
mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->Y7M s bo(w2n bo+88)frame ->
caller_path YLb YkD first p s ->Y7M first bo(w2n bo+88)frame.
Lemma Yhbc {F} mark target(t:state 64 F)p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma YiNs:YcpS YkD.
Proof. intros F s first bo fr M Own Start Path;rewrite <-(Yhbc _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma YiNr a b:YLb(Seq a b)=false ->
(forall F(s t:state 64 F)bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->
Y7M s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->Y7M t bo(w2n bo+88)frame) ->
YcpS b ->YcpS(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply YP;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma YiIw off e:32<=off<88 ->forall F(s t:state 64 F)bo frame,
mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->Y7M s bo(w2n bo+88)frame ->
evaluate(panLang.Store(Yfl(strlit "bo")off)e,s)=(None,t) ->Y7M t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own(Bo & Floor & Held)Run;pose proof(proj2(Ybi _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h & _ & Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr(memory s) (memory t));[|exact Held].
intros x X;apply(Ysh s t(Yfl(strlit "bo")off)e(bo+n2w off)%w(w2n bo+32)M(Ydy s _ _ _ Bo));[rewrite Yq by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma YfY7 k n sh args b:YcpS b ->YcpS(DecCall n sh(YNN k)args b).
Proof.
intros Next F s first bo fr M Own(Bo & Floor & Held)Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:QJ.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound |- _=>
destruct(YaFL k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia)Held E)as(Floor' & Held');
pose proof(Yzm _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 M)Call ltac:(destruct k;reflexivity))as Allowed;
pose proof(Yao _ _(proj1 block_output_name_checked) (p,en) (proj1 M)Allowed _ _ E)as G;
apply(Next F bound first bo fr(YP _ en _ _ E M)Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma YhQ5:forall F(s t:state 64 F)bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->
Y7M s bo(w2n bo+88)fr -> evaluate(YcaM,s)=(None,t) ->Y7M t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & _ & L & E & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YeeM F(set_locals ls(dec_clock s))mid bo(w2n bo+88)fr rv ltac:(intros x X;pose proof(Own x X);lia)M Live E).
Qed.
Theorem YhiP:YcpS Yth.
Proof.
repeat first[apply YiNs|apply(YfY7 BlockAllocate)|apply(YfY7 BlockList)|
apply YiNr;[reflexivity|first[apply YiIw;cbn;lia|exact YhQ5|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as <-;exact Live]|]].
Qed.
Import Qbc7 QbH.
Definition Yfrl:=spine_route YLb Yth.
Example array_to_beacon_checked:unique_route Yfrl YLb Yth YkD /\
spine_check Yfrl YLb YLb Yth=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YiNt {F}(start first:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YkD first ->lower<=clock first ->
exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w /\
Yj first bo 24=panSem.Word array /\w2n bo+88<=w2n array<=w2n Yy /\array=Yaa bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route & Scan).
destruct(Ye9 _ _ _ _ start first Route(proj1 M)At)as(pub & Pub & Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(Yd3 _ _ _ _ _ Path)as R.
pose proof(YaH _ _ _ _ R)as Time.
destruct(Yd17 start pub lower M B U P Pub ltac:(lia))
as(bo & arr & n & hp & _ & G & D & Slot & Gap & Fit & H & Hi & Exact).
set(fr:=Yij(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:Y7M pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(YhiP F pub first bo fr Mp Own Ready(YxG _ _ _ _ _ pub first Route Scan(proj1 Mp)Path))as(Bo & Floor & Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End Qa6H.

Module QPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qab Qan QbG Qbi QgF Qah QZ QlL QaL.
Local Definition pending_publication(p:prog 64):=match p with
|Seq(Store _(Var Local k))_=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:Ypz pending_publication Yth.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdL0 input ctxt s0 k rows tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YiN rows ->
Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->
exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w /\
Yj rows bo 24=Word tx /\w2n YF<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yks _ _ _ _ _ unique_publication_parent(proj1 M)At eq_refl)as(u & Pub & Edge).
destruct(Yc3K start u M Base Sites Pub)
as(bo & arr & w & top & (init & Seen & Heap) & A & _ & Bo & Dom & Slot & Gap & _).
destruct(YdJL start init Yaq M Base eq_refl Seen)as(ptr & Hp & Low & _).
unfold Yo in Heap;rewrite Heap in Hp;injection Hp as <-.
assert(C:code u=Yi)by exact(YN _ _(proj1 M)_ _ Pub).
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;discriminate Look.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
destruct(YaUe u vs Args)as(n & N & ->).
destruct(YpR u _ _ _ _ _ _ _ _ _ C Yet(ex_intro _ _(conj Args(conj Look Tick)))Args)as(Sh & Ls).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdK en z(YFE n)rv C ltac:(subst;reflexivity)E)
as(old & Hp & Space & Cap & -> & Mem & G)end.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as <-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold Yj in *;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End QPR.

Module QbyY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import QY Qdu Quu Qak Qmo QaF QaJ QU Qc2 QqT QAG QPQ Qg1 QSJ Qat QZ.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeNR off high:exp 64:=Op asm.Add
([Ya7(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then[panLang.Const(n2w 8)]else[])).
Definition YbhQ off key high:prog 64:=Store(YeNR off high)
(RField(if high:bool then 1 else 0)(Var Local key)).





Lemma YgwP {F}(s:state 64 F)bo arr idx off high:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
Yj s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->
eval s(YeNR off high)=Some(ValWord(if high then(Yom arr idx+n2w 8)%w else Yom arr idx)).
Proof.
intros B D W I;pose proof(YNt s(Yfl(strlit "bo")off)_ _(Ydy _ _ _ _ B)D W)as R.
change(eval s(Ya7(strlit "bo")off)=Some(ValWord arr))in R.
unfold YeNR;remember(Ya7(strlit "bo")off)as e in *.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Theorem YfVw {F}(s u t:state 64 F)bo arr idx off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
Yj s bo off=panSem.Word arr ->Ya s(strlit "index")idx ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>Yom arr idx ->
evaluate(YbhQ off key false,s)=(None,u) ->evaluate(YbhQ off key true,u)=(None,t) ->
let dst:=Yom arr idx in memory t dst=Word ptr /\memory t(dst+n2w 8)%w=Word len /\
forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(YbE _ _ _ _ _ _(YgwP s bo arr idx off false B D W I)V First)as(_ & Ptr & Kept).
destruct(Ybi _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:Yj u bo off=Word arr)by(unfold Yj;rewrite Kept by exact Sep;exact W).
assert(Iu:Ya u(strlit "index")idx)by(unfold Ya;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(YbE _ _ _ _ _ _(YgwP u bo arr idx off true Bu Du Wu Iu)Vu Second)as(_ & Len & Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End QbyY.

Module QbNv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhCK {F}(s u t:state 64 F)bo arr h i off key ptr len frame:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
Yj s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>Yom arr(n2w i) ->
w2n arr+16*(i+1)<=w2n h ->YuY h ptr len ->len<>n2w 0 ->
Yod s arr h i ->holds frame(memory s) ->
Yh8(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=YpN arr i) ->
evaluate(YbhQ off key false,s)=(None,u) ->evaluate(YbhQ off key true,u)=(None,t) ->
Yod t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(YfVw s u t bo arr(n2w i)off key ptr len Bo D W Ix Value Away First Second)
as(Ptr & Len & Other).
destruct(Yzr arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(Yir5 s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(Y1c frame _(memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End QbNv.

Module QRp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import QbNv QZ.
Lemma YaQm arr h n a:cells(Y5m arr h n)a ->
w2n arr+16*n<=w2n h ->w2n arr<=w2n a /\w2n a+8<=w2n arr+16*n.
Proof.
intros(j & J & [->| ->])Fit.
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold YpN;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma Ylof src other h i k:
w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h ->
(w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->
Yh8(cells(Y5m other h k))(fun a=>a=(src+n2w(16*i))%w \/a=YpN src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(YaQm _ _ _ _ Cell Other)as Old.
assert(New:cells(Y5m src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(YaQm _ _ _ _ New Fit);lia.
Qed.
Theorem Yfqz {F}(s u t:state 64 F)bo arr other mark i k off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
Yj s bo off=Word arr ->Ya s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>Yom arr(n2w i) ->
w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark ->
(w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->
YuY mark ptr len ->len<>n2w 0 ->
Yod s arr mark i ->Yod s other mark k ->
evaluate(YbhQ off key false,s)=(None,u) ->evaluate(YbhQ off key true,u)=(None,t) ->
Yod t arr mark(i+1) /\Yod t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(YhCK s u t bo arr mark i off key ptr len(Y5m other mark k)
Bo Slot Array Ix Value Away Fit Range Nz Prefix Other(Ylof arr other mark i k Fit Room Order)First Second).
Qed.
End QRp.

Module QbSa.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QcfW QaO3 QRH Qoa Qfh Qcqp QQ Qad QbP Qan QbY QZ Qae Qaw QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma YfOI(n:N):1<=n<=heapEnd ->
w2n(n2w n:word 64)=n /\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem YkOZ {F}(s t:state 64 F)hp fp sp mark ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
w2n YF<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yy ->
evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YuY mark ptr len /\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(Ydfy s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n YF)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr & n & Bound & Size & ->);destruct(YfOI n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply Ydy5;lia|exact Nz]].
Qed.
Theorem YkOz {F}(s t:state 64 F)hp st pad front mark ret:
mapped s ->Yo s hp ->YbY s st pad front ->
w2n YF<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yy ->
evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YuY mark ptr len /\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(YeqF s t hp st pad front ret M H ltac:(lia)S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n YF)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr & n & Dest & Size & ->);destruct(YfOI n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply Ydy5;lia|exact Nz]].
Qed.
End QbSa.

Module QbWZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Import extra.
Import QaM QJ.
Local Opaque evaluate.
Lemma Yc6C {F} k sh f args p q tail(s t:state 64 F)ret vs pc ls rt val z mid after:
let binding:=DecCall k sh f args(Seq p(Seq q tail))in let bound:=set_var k val(set_locals(locals s)z)in
evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(YAU _ _ _ _ _ _ _ _ _ _(reached_root binding s)Run)
as(vals & pc' & ls' & rt' & val' & z' & last & A' & L' & _ & Body' & At & _).
rewrite A in A';injection A' as <-;rewrite L in L';injection L' as <- <- <-;rewrite Body in Body';injection Body' as <- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End QbWZ.

Module QcVI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import QRp QbNv QbSa Qoa QlL QqT QJ QQ QN Qam QaB Qat QPX QZ Qaw Qae Qad Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QbWZ.
Import QaJ.
Theorem YlAN {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
Yj s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n YF<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n Yy ->
YMt s tx rc mark i ->evaluate(Yam0,s)=(Some(panSem.Return ret),t) ->
exists(v finish:state 64 F),reached Yam0 s YsE v /\Ya v(strlit "index")(n2w i) /\evaluate(YsE,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
Yod v tx mark(i+1) /\Yod v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap[Tx Rc]Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(Yh guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YkOZ en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
destruct(proj2(Ydfy en z hp fp sp _ M A O Wrap))as(next & P & Ord & Grow & Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->Yod s arr mark i ->Yod u arr mark i).
{ intros arr Bound H;apply(holds_local(Y5m arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(YaQm arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(YeqO en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yj u bo 24=Word tx).
{ unfold Yj;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(YXn false)_ u finish ret eq_refl End)as(mid & First & Rest).
destruct(YaB(YXn true)_ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 24)%w<>Yom tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(Yzr tx i 8)),!Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply Yc6C;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold Ya;rewrite(proj1(Ybi _ _ _ _ Second)),(proj1(Ybi _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(Yfqz u mid v bo tx rc mark i i 24(strlit "enc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_introl Order)Range Nz(Old tx ltac:(lia)Tx) (Old rc Fit Rc)First Second).
Qed.
End QcVI.

Module Qdmg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import QRp QbNv QbSa Qoa QlL QqT QJ QQ QN Qam QaB Qat QPX QZ Qaw Qae Qad Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QbWZ.
Import QcVI Qm6 Qab Qaa Qaf.
Theorem YkhP {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
Yj s bo 24=Word tx ->Ya s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n YF<=w2n hp ->w2n mark<=w2n Yy ->
(forall enc next,reached Yar s Yam0 enc ->Yo enc next ->w2n next+17<=w2n mark) ->
YMt s tx rc mark i ->evaluate(Yar,s)=(Some(panSem.Return ret),t) ->
exists(v finish:state 64 F),reached Yar s YsE v /\Ya v(strlit "index")(n2w i) /\evaluate(YsE,v)=(Some(panSem.Return ret),finish) /\
memory t=memory finish /\Yod v tx mark(i+1) /\Yod v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room[T R]Run.
destruct(Yd2s s t ret M Run)as(enc & Site & Whole & Loc & Gb & Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next & P & Ord & Grow & Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:Yj enc bo 24=Word tx)by(unfold Yj;rewrite Same;exact Slot).
assert(IndexE:Ya enc(strlit "index")(n2w i))by(unfold Ya;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp -> Yod s arr mark i ->Yod enc arr mark i).
{ intros arr Span Init;apply(holds_local(Y5m arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(YaQm arr mark i a Owned ltac:(specialize(Room enc next Site(proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_ & _ & _ & _ & Ecell);exact Ecell. }
destruct(YlAN enc t ret bo tx rc mark next fp sp i Me P Ord(eq_trans Gb Bo)DomE SlotE IndexE BoLow Order ltac:(lia)ltac:(lia) (Room enc next Site(proj1 P))Cap(conj(Keep tx ltac:(lia)T)(Keep rc Fit R))Whole)
as(v & finish & At & IndexV & Tail & End & Pair).
exists v,finish;exact(conj(Yn _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End Qdmg.

Module Qw8.
Import QcN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import QRp QbNv QbSa Qoa QlL QqT QJ QQ QN Qam QaB Qat QPX QZ Qaw Qae Qad Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QRH QbY ProtectedGlobal Qa2 Qa8 QaM.
Definition YwY:=match find_binding(strlit "rc")Yex with Some p=>p|_=>Skip end.
Definition YsI:=match YwY with DecCall _ _ _ _(Seq _(Seq _ tl))=>tl|_=>Skip end.
Local Lemma YgOB {F}:@global_frame(strlit "bo")F(Yh guestFn_encode_receipt).
Proof. apply(YbD _ _(Ybw _ 16));vm_compute;reflexivity. Qed.
Import QbWZ.
Theorem Ykyt {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:
mapped s ->Yo s hp ->YbY s st pad front ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->
Yj s bo 32=Word rc ->Ya s(strlit "index")(n2w i) ->
w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->
w2n YF<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n Yy ->
Yod s tx mark(i+1) ->Yod s rc mark i ->
evaluate(YwY,s)=(Some(panSem.Return ret),t) ->
exists(v finish:state 64 F),reached YwY s YsI v /\evaluate(YsI,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
YMt v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YkOz en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
pose proof(Ybq2 en z hp st pad front _ M A ltac:(lia)O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->Yod s arr mark k ->Yod u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(Y5m arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(YaQm arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(YgOB en z _(proj1 M)Wrap);exact Bo).
assert(SlotU:Yj u bo 32=Word rc).
{ unfold Yj;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(YbhQ 32(strlit "rc")false)_ u finish ret eq_refl End)as(mid & First & Rest).
destruct(YaB(YbhQ 32(strlit "rc")true)_ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 32)%w<>Yom rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(Yzr rc i 8)),!Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply Yc6C;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(Yfqz u mid v bo rc tx mark i(i+1)32(strlit "rc")ptr len BoU Du SlotU Iu Enc Away ltac:(lia)ltac:(lia) (or_intror Order)Range Nz(Old rc i ltac:(lia)ltac:(lia)Rc) (Old tx(i+1)ltac:(lia)ltac:(lia)Tx)First Second)as(R & T);exact(conj T R).
Qed.
End Qw8.

Module QRI.
Import QcN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import QRp QbNv QbSa Qoa QlL QqT QJ QQ QN Qam QaB Qat QPX QZ Qaw Qae Qad Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Import Qw8 QaM Ql7 Qe7 Qag.
Example receipt_after_transaction_stores:
prefix_target(YuD(strlit "rc"))[strlit "index"]YsE=Some YwY.
Proof. vm_compute;reflexivity. Qed.
Theorem YdS1 {F}(s t:state 64 F)ret:
evaluate(YsE,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path(YuD(strlit "rc"))YwY u YsE s /\
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\
evaluate(YwY,u)=(Some(panSem.Return ret),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros Run;destruct(YgP _ _ _ _ receipt_after_transaction_stores YsE s s t ret(reached_root _ _)Run)
as(u & last & Cut & At & Slots & End).
destruct(YrI _ _ _ _ _ Cut _ _ End)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End QRI.

Module QRD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbyY QPU Qfh QeF Qfr Quu QU Qdu QY QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import QRp QbNv QbSa Qoa QlL QqT QJ QQ QN Qam QaB Qat QPX QZ Qaw Qae Qad Qan Qaj QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate Yi.
Import QbWZ.
Import QcVI Qm6 Qab Qaa Qaf.
Import Qdmg QRI Qw8 QaM Ql7 Qtr Qao Qa3 QbY.
Definition YdNB {F}(s:state 64 F)tx rc(mark:word 64)i:=exists bo hp fp sp,
YaL s hp fp sp /\YbK hp fp sp /\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\
memaddrs s(bo+n2w 24)%w /\Yj s bo 24=Word tx /\w2n bo+88<=w2n tx /\
w2n tx+16*(i+1)<=w2n rc /\w2n rc+16*i<=w2n hp /\w2n YF<=w2n hp /\w2n mark<=w2n Yy /\
(forall enc next,reached Yar s Yam0 enc ->Yo enc next ->w2n next+17<=w2n mark) /\
(forall u,reached Yar s YwY u ->exists heap st pad front,
Yo u heap /\YbY u st pad front /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 32)%w /\Yj u bo 32=Word rc /\w2n front<=w2n bo /\w2n rc+16*(i+1)<=w2n heap /\
w2n YF<=w2n heap /\w2n heap+9<=w2n mark).
Definition YeTv {F}(s:state 64 F)tx rc mark i:=
(forall v u,reached Yar s YsE v ->caller_path(YuD(strlit "rc"))YwY u YsE v ->
Yod v tx mark(i+1) ->Yod v rc mark i ->
Yod u tx mark(i+1) /\Yod u rc mark i) /\
(forall v finish ret,reached Yar s YsI v ->
evaluate(YsI,v)=(Some(panSem.Return ret),finish) ->
YMt v tx rc mark(i+1) ->YMt finish tx rc mark(i+1)).
Theorem YkhO {F}(s t:state 64 F)ret tx rc mark i:
mapped s ->Ya s(strlit "index")(n2w i) ->YdNB s tx rc mark i ->
YeTv s tx rc mark i ->YMt s tx rc mark i ->
evaluate(Yar,s)=(Some(panSem.Return ret),t) ->YMt t tx rc mark(i+1).
Proof.
intros M Index(bo & hp & fp & sp & A & O & Bo & Dom & Slot & BL & Order & Fit & Front & Cap & Room & Layout) [Middle Suffix]Initial Run.
destruct(YkhP s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)
as(v & end1 & At & Iv & Tail & Mt & Tx & Rc).
destruct(YdS1 v end1 ret Tail)as(u & last & Cut & Lu & Receipt & Ml & _).
assert(AtU:reached Yar s YwY u)by(eapply Yn;[exact At|apply Yac;exact(YEt _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap & st & pad & front & H & Scr & Bu & Du & SlotU & Floor & FitU & FrontU & RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu & Ru).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold Ya;rewrite Lu;exact Iv).
destruct(Ykyt u last ret bo tx rc mark heap st pad front i(path_mapped _ _ _ _ M AtU)H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)
as(w & finish & Step & End & Mw & Pair).
pose proof(Suffix w finish ret(Yn _ _ _ _ _ _ AtU Step)End Pair)as Kept.
unfold YMt,Yod in *;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End QRD.

Module QaDk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb.
Import Qf1 Qef.
Import QBu QbR QgF Qbk QaU QcG Qd8 Qct QaS QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qah Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi.
Local Opaque guestAst Yi Ybe.
 

Import Qqz Qan Qjr QbY Qaa.
Theorem Yc0o {F}(s u v:state 64 F)p q:mapped s ->base_addr s=n2w sourceBase ->
Yid p=true ->reached QG.entry_call s p u ->reached p u q v ->YbY v Yc3 Yc2 YF.
Proof.
intros M Base Mark Path Child;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(first & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YaTr Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YaTr Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YaTr YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge q v(Qaa.Yn _ _ _ _ _ _ T3 Child)).
Qed.
End QaDk.

Module QRq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QlL QaL.
Import Qb0 Qam QA4.
Import QYt Qaw QbyQ QRD Qw8 QjZ Qct QcI Qd8 QaDk QcG QaS Qbk QbY Qab.
Local Definition YeTw(p:prog 64):=YuM p || match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(YaE YeTw Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:
forallb(cut_entry Yid YuM Yvo)(functions guestAst)=true /\
Ye0 Yid YuM Yvo QG.entry_call=true /\
Ye0 Yid YuM Yvo Yar=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycpz input ctxt s0 k rows en top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YiN rows ->
reached YiN rows Yar en ->Yo rows top ->w2n top<=w2n Yy ->
(exists hp fp sp,YaL en hp fp sp /\YbK hp fp sp /\w2n top<=w2n hp) /\
forall u,reached Yar en YwY u ->exists hp,Yo u hp /\w2n top<=w2n hp<=w2n Yy /\
YbY u Yc3 Yc2 YF.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Rows Within)as At.
assert(Floor:YaG(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached YiN rows p u ->YeTw p=true ->
exists hp,Yo u hp /\w2n top<=w2n hp<=w2n Yy).
{ intros p u Site Mark;exact(Yo8 YeTw YiN rows u p(w2n top)outside_heap_writers
(YN _ _(proj1 M)_ _ Rows)ltac:(pose proof receipt_array_cuts;tauto)Floor Site Mark). }
split.
- destruct(YhiV start en M Base Sites At)as(hp & fp & sp & Ptr & Ord).
destruct(Heap _ _ Within eq_refl)as(h & H & Low & _).
pose proof(proj1 Ptr)as P;change(Yo en hp)in P;unfold Yo in H,P;rewrite P in H;injection H as <-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(Yn _ _ _ _ _ _ Within Visit)eq_refl)as(hp & H & B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed & Root & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p & s & Mark & Seen & Path).
exact(Yc0o start s u p YwY M Base Mark Seen(Yn _ _ _ _ _ _ Path Visit)).
Qed.
End QRq.

Module QRZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QlL QaL.
Import QPR Qb0 Qam QA4.
Theorem Yeob input ctxt s0 k rows en tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YiN rows ->
Ya rows(strlit "txs")tx ->Ya rows(strlit "rcs")rc ->reached YiN rows Yar en ->
exists bo published,reached YiN rows Y0F published /\reached Y0F published Yar en /\
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w /\
memaddrs published(bo+n2w 32)%w /\Yj published bo 24=Word tx /\Yj published bo 32=Word rc /\
w2n YF<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(YdL0 input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo & Bo & Dom & Slot & Front & Gap).
pose proof receipt_array_cuts as(_ & _ & _ & _ & _ & _ & _ & Shape).
rewrite Shape in To.
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(q & t & Edge & Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Put)].
{ destruct(Ya5 _ _ _ _ Way)as[(Bad & _)|(p & u & E & _)];[discriminate Bad|inversion E]. }
destruct(YbE rows t _(Var Local(strlit "rcs"))_ rc(Ydy rows _ _ 32 Bo)Rc Put)as(Address & Written & Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(Ybi _ _ _ _ Put)as(_ & G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold Yj in *;rewrite Other by exact Diff;auto.
Qed.
End QRZ.

Module QRy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QRD Qw8 QjZ Qab QRC QbY QlL.
Definition YgIm {F}(rows en:state 64 F)tx rc :=
forall bo published,reached YiN rows Y0F published ->reached Y0F published Yar en ->
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->
Yj published bo 24=Word tx ->Yj published bo 32=Word rc ->
Yj en bo 24=Word tx /\forall u,reached Yar en YwY u ->Yj u bo 32=Word rc.
Definition YgLB {F}(en:state 64 F)(mark:word 64):=
(forall u hp,reached Yar en Yam0 u ->Yo u hp ->w2n hp+17<=w2n mark) /\
(forall u hp,reached Yar en YwY u ->Yo u hp ->w2n hp+9<=w2n mark).
Theorem YkhE input ctxt s0 k rows en caller site tx rc mark top n i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YiN rows ->
reached YiN rows Yar en ->lreach YiN rows site caller ->
Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->i<n ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yo rows top ->
w2n top<=w2n mark<=w2n Yy ->YgIm rows en tx rc ->YgLB en mark ->
YdNB en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive[TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(YiQ k0 YiN rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)ProofBatch0060.QRC.receipt_tail_slots k0 A). }
unfold Ya in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(Yeob input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)
as(bo & pub & Edge & To & Bo & D24 & D32 & T24 & T32 & Front & Left).
destruct(Ycpz input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))
as((hp & fp & sp & P & O & High) & Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T & R).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached Y0F pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")YnH Y0F=true)At));exact Bo. }
assert(Domain:forall p z,reached Y0F pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h & H & B & Layout).
pose proof(Yn _ _ _ _ _ _ To Visit)as A.
exists h,Yc3,Yc2,YF.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End QRy.

Module QbSb.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qab QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qci QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qf5 QbR Qhv Qb2.
Import Qhl QgG.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4.
Import QdT Qg3 QgY Qhr Qhu Qbc7 Qa6H QagF QbD QFT Qqh QOd Ql7 QJF QZ QaL QaS QA4 Qam Qaf QaM Qak QaZ Qbz Qd5 Qbu Qat Qad.
Import Qbd.

Import QRy Qw8 QlL Qcm Qpw QkR Qbi.
Definition YiBj(p:prog 64):=p=Yam0 \/ p=YwY.
Theorem YiBg {F}(s t:state 64 F)p hp ret:
YiBj p ->code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->YaG(w2n hp)(globals t).
Proof.
intros[->| ->]C H Cap Run;
lazymatch type of Run with evaluate(?q,_)=_=>refine(Yhk q s t(w2n hp)ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End QbSb.

Module Qaav.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem Ybn3 {F} p(s u v:state 64 F)goal:checked_binding_spine p=true ->code s=Yi ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YdlM;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Qaav.

Module QalC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Import QaZ Qaa.
Fixpoint route_root_checks(ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with
|[]=>true
|_::rest=>let tag:=path_mark rest mark in
negb(tag root) && excludes_site(YhI tag(Yi6 tag))(fun _=>true)root && route_root_checks rest mark root end.
Theorem YasZ {F} ds mark body goal root(start entry last:state 64 F):
unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=Yi ->
reached QG.entry_call start root entry ->reached root entry goal last ->
exists s,reached root entry body s /\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[-> _];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl & Parents) & Only & _ & _)Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u & At & Steps).
destruct(Ygb _ _ _ Decl Parents root entry u b(YN _ _ C _ _ Base)OK Off At(Ybmh _ _ _ _ Tail))
as(a & s & V & Step & [Marked|(f & args & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(Yc9(Yi6(path_mark rest mark))_ _ _ _ C(Yn _ _ _ _ _ _ Base V)Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End QalC.

Module Qbld.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QlL Qoa.
Definition YlAO(p:prog 64):=match p with DecCall k _ f _(Seq(Store _(RField 0(Var Local n)))_)=>bool_decide(k=strlit "enc") && bool_decide(f=strlit "encode_transaction") && bool_decide(n=strlit "enc")|_=>false end.
End Qbld.

Module Q92.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qab QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qci QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qf5 QbR Qhv Qb2.
Import Qhl QgG.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4.
Import QdT Qg3 QgY Qhr Qhu Qbc7 Qa6H QagF QbD QFT Qqh QOd Ql7 QJF QZ QaL QaS QA4 Qam Qaf QaM Qak QaZ Qbz Qd5 Qbu Qat Qad.
Import Qbd.

Import QRy Qw8 QlL Qcm Qpw QkR Qbi.

Import QbSb Qaav QAc QRY Qdb QalC Qbld Qe7.
Definition Ykyi(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then YlAO else Ykyi.
Definition Ycl1(tx:bool):=if tx then Yam0 else YwY.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=Ycl1 tx in
forallb(YaE mark Yxc)(functions guestAst)=true /\
checked_binding_spine mark Yxc Yar=true /\mark site=true /\
prefix_target mark[]Yar=Some site.
Proof. intros[];vm_compute;repeat split;reflexivity. Qed.
Theorem Yksl {F}tx(s t u:state 64 F)ret:
code s=Yi ->reached Yar s(Ycl1 tx)u ->
evaluate(Yar,s)=(Some(panSem.Return ret),t) ->
exists last,evaluate(Ycl1 tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed & Scan & Name & Route).
destruct(YgP _ _ _ _ Route Yar s s t ret(reached_root _ _)Run)as(enc & last & Way & Visit & Slots & Eval).
destruct(YrI _ _ _ _ _ Way _ _ Eval)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
pose proof(Ybn3(encoder_mark tx)Yxc Closed Yar s u enc(Ycl1 tx)Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.



Import QRq.
Definition Ybwj {F}(last:state 64 F)(mark:word 64):=
forall endp,Yo last endp ->w2n endp<=w2n Yy ->w2n endp+17<=w2n mark.
Theorem YiBi input ctxt s0 k rows en last top mark ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YiN rows ->
reached YiN rows Yar en ->Yo rows top ->w2n top<=w2n Yy ->
evaluate(Yar,en)=(Some(panSem.Return ret),last) ->Ybwj last mark ->YgLB en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rows En))as Me.
destruct(Ycpz input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp & fp & sp & P & O & _) & Receipt).
assert(Bound:forall tx u next,reached Yar en(Ycl1 tx)u ->Yo u next ->w2n next<=w2n Yy ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(Yksl tx en last u ret(proj1 Me)Visit Run)as(z & Tail & Frame).
destruct(YiBg u z(Ycl1 tx)next ret ltac:(destruct tx;[left|right];reflexivity) (YN _ _(proj1 Me)_ _ Visit)Heap Limit Tail)
as(endp & Ptr & Grow & LimitEnd);rewrite <-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(Yd2s en last ret Me Run)as(enc & Site & _ & _ & _ & Old).
destruct(encoder_spines true)as(Closed & Scan & Name & _).
pose proof(Ybn3(encoder_mark true)Yxc Closed Yar en u enc Yam0 Scan(proj1 Me)Name Visit Site)as <-.
destruct(Old(n2w 0)hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low & _);unfold sourceBase in Low;lia))as(h & Q & Ord & _).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as <-.
exact(Bound true u next Visit Heap(proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h & P0 & (_ & Hi) & _);unfold Yo in P0;rewrite Heap in P0;injection P0 as <-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End Q92.

Module Qcq5.
Import QbN.
Import Qaf.
Import Qc2.
Import extra.
Import Qc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QaNQ QM2 QcqE Qb8E Q53 Qm6 QsL ProtectedGlobal Qa2 QaP QQ.
Import QaC Qb0 Qay QaH Qaa.
Import QbR8 Qio QN8.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
QJ.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem Yf9B {F}(s t:state 64 F)i:
code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(Yd1,s)=(None,t) ->
exists d z en last val ret,reached Yd1 s Ypd d /\
evaluate(Ypd,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached Yd1 s Yar en /\Ya en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(Yar,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last /\globals d=globals s.
Proof.
intros C Ix Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & D & Cont & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ypd,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in *;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in *.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter & Sh & Rt).
assert(Rd:reached Yd1 s Ypd d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached Yd1 s Yaza c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(Ypm _ _ _ _ Cont)as(c0 & Sk & Tail);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(Ypm _ _ _ _ Tail)as(mid & RunCall & End).
assert(Site:reached Yd1 s YLL c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(YbI _ _ _ _ _ RunCall Logic.I)as(vals & p & binds & sh & ret & last & A & L & Body & _ & ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold Ya in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yar,One)))by(vm_compute;reflexivity).
destruct(YbJX c _ _ _ _ _ _ _ _(YN _ _ C _ _ Rc)Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tick:clock c<>0)by(exact(YkY _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:QJ.entry_call c(strlit "process_transaction")[loc "tx";loc "i"]Yar ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick)))end.
assert(At:reached Yd1 s Yar en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:Ya en(strlit "index")(n2w i))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ypm _ _ _ _ End)as(tmp & Sk & Inc);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(YcU _ _ _ _ Inc)as(advance & _ & ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.

Theorem YirY {F}(s t:state 64 F)i:
code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(Yd1,s)=(None,t) ->
exists d z en last val ret,reached Yd1 s Ypd d /\
evaluate(Ypd,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached Yd1 s Yar en /\Ya en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(Yar,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros C Index Run.
destruct(Yf9B s t i C Index Run)as(d & z & en & last & val & ret & Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End Qcq5.

Module Qdmh.
Import Qad.
Import QaH Qay.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb0 Qbl Qd3 Qdz QU Qa5 QN QT Qae Qc2.
Open Scope N_scope.
Import Q2j QA4 QJ QeF.
Import QPX QbWY Q92 QaS Qaf Qcq5 Qmb Qaa Qam.
Theorem Ykej {F} root(start s t:state 64 F)ds js tx rc mark limit:
block_transactions s t ds js ->code start=Yi ->(forall low,YaG low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start YeU head ->Yal tx_guard head=true ->
evaluate(Yd1,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->
i<limit ->Ybwj next mark ->YMt head tx rc mark i ->YMt next tx rc mark(i+1)) ->
forall i,i+N.of_nat(List.length ds)<=limit ->reached root start YeU s ->Ya s(strlit "i")(n2w i) ->
YMt s tx rc mark i ->YMt t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(YcXa root start s u At H H0))as Next.
pose proof(YhS(strlit "i")Yd1 1 eq_refl(dec_clock s)(n2w i)Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:Ybwj u mark).
{ intros hp P0 Cap0.
assert(Floor:YaG(w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _(YlzV _ _ _ _ _ Trace(YN _ _ C _ _ Next)Floor));lia. }
specialize(IHTrace End(i+1)ltac:(lia)Next Stride(Step _ _ _ At H H0 Ix ltac:(lia)Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem YhD8 {F} root(start s t:state 64 F)tx rc mark n:
code start=Yi ->reached root start YeU s ->evaluate(YeU,s)=(None,t) ->
Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaG low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start YeU head ->Yal tx_guard head=true ->
evaluate(Yd1,dec_clock head)=(None,next) ->Ya head(strlit "i")(n2w i) ->
i<n ->Ybwj next mark ->YMt head tx rc mark i ->YMt next tx rc mark(i+1)) ->
YMt t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(YaQ YI YeU s)as(k & Work).
destruct(YhkY s t _ k(YN _ _ C _ _ At)Run Work)as(_ & Full);destruct(Full eq_refl)as(ds & js & Trace & _).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(YlzU _ _ _ _ _ _ Trace Ix Num)as H.
change(YfG(n2w 0))with 9223372036854775808 in H.
unfold YfG in H;rewrite w2n_n2w in H.
change(dimword 64)with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite(N.mod_small n)in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(Ykej root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia)At Ix)as FullPrefix.
rewrite <-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:
memory t=memory s ->YMt s tx rc h i ->YMt t tx rc h i.
Proof. unfold YMt,Yod;intros E;rewrite E;trivial. Qed.
Theorem YhOh {F} root(start s t:state 64 F)tx rc mark n:
code start=Yi ->reached root start YeU s ->evaluate(YeU,s)=(None,t) ->
Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,YaG low(globals t) ->low+32<=w2n mark) ->
(forall head d z v i,reached root start YeU head ->Yal tx_guard head=true ->
Ya head(strlit "i")(n2w i) ->i<n ->reached Yd1(dec_clock head)Ypd d ->
evaluate(Ypd,d)=(Some(panSem.Return v),z) ->YMt d tx rc mark i ->YMt z tx rc mark i) ->
(forall head en last ret i,reached root start YeU head ->Yal tx_guard head=true ->
Ya head(strlit "i")(n2w i) ->i<n ->reached Yd1(dec_clock head)Yar en ->
Ya en(strlit "index")(n2w i) ->evaluate(Yar,en)=(Some(panSem.Return ret),last) ->
Ybwj last mark ->YMt en tx rc mark i ->YMt last tx rc mark(i+1)) ->
YMt t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(YhD8 root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(YirY(dec_clock head)next i(YN _ _ C _ _ Site)Index Iter)
as(d & z & en & last & val & ret & Rd & D & Md & Rp & Id & Me & Body & Mt & G).
assert(R:Ybwj last mark)by(unfold Ybwj,Yo in *;rewrite <-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D(descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt
(Process head en last ret i Site Active Index Small Rp Id Body R(descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End Qdmh.

Module Qdmi.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD3 Ql7 Qb2 QcG Qct QcI Qd8 Qax QJ Qad Qae QN QaS.
Open Scope N_scope.

Import Qtr QaM Qb0 Qa3 Qao Qbv9 QFT Qat Qak Qbz.
Import Qaf.
Local Definition YeNP(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaE YeNP writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(YaE(YuD(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhQE {F}(last caller:state 64 F)site args mark low:
code last=Yi ->YaG low(globals last) ->lreach Ygg last site caller ->
YJ site(strlit "build_mpt_indexed")args ->Yo caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(YBI(YuD(strlit "txroot"))(strlit "build_mpt_indexed")Ygg QaD3.tx_root_allocation last caller site args eq_refl P Here)
as(mid & Pre & Path).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Pre))as Visit.
destruct(Yo8(YuD(strlit "txroot"))Ygg last mid QaD3.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)
as(hp & H & Bound & Cap).
pose proof(YN _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(YerO mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u & Enter & Rest & _ & _ & Heap & Grow & Hi).
pose proof(YcV _ _ _ _ Cm Enter)as Cu.
assert(Seen:YeNP site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>
destruct(Yo8 YeNP q u caller site(w2n(Yaa hp(n2w 32)))outside_writers Cu eq_refl ltac:(exists(Yaa hp(n2w 32));split;[exact Heap|lia]) (Yac _ _ _ _ Rest)Seen)as(actual & A & Fit & _)end.
unfold Yo in A;rewrite Mark in A;injection A as <-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End Qdmi.

Module QbCB.
Import QaH Qay.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb0 Qbl Qd3 Qdz QU Qa5 QN QT Qae Qc2.
Open Scope N_scope.
Import Q2j QA4 QJ QeF.
Import QPX QcVH Qmb Qaf Qaa Qam.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F)tx rc h i:
memory t=memory s ->YMt s tx rc h i ->YMt t tx rc h i.
Proof. unfold YMt,Yod;intros E;rewrite E;trivial. Qed.
End QbCB.

Module Qa79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Import QbfL QFT QPX QbCB Qmb Q2j QaH Qay Qa5.
Lemma active_transaction_iteration {F}(s:state 64 F):
Yal tx_guard s=true ->reached YeU s Yd1(dec_clock s).
Proof.
intros Active;unfold Yal in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma YirV arr mark(top:word 64)i:
w2n arr+16*i<=w2n top ->owned_below(Y5m arr mark i)top.
Proof.
intros Fit a(j & J & [->| ->]).
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold YpN;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem Yino input ctxt s0 k rows d z tx rc mark top i val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YiN rows ->
Yo rows top ->w2n top<=w2n Yy ->reached YiN rows Ypd d ->
w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->
evaluate(Ypd,d)=(Some(panSem.Return val),z) ->YMt d tx rc mark i ->
YMt z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run[A B].
assert(Floor:YaG(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->Yod d arr mark i ->Yod z arr mark i).
{ intros arr Room Before;apply(YgLt input ctxt s0 k YiN rows d z(w2n top)(Y5m arr mark i)val D
ltac:(pose proof receipt_array_cuts;tauto)Sites At Floor Site(YirV arr mark top i Room)Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End Qa79.

Module Qa9m.
Import Qdmh Qdmi.
Import Q92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Import QbfL QFT QPX QbCB Qmb Q2j QaH Qay Qa5.
Import Qa79 Qbv8 Qbv9 QdP Qo4.
Definition Ydif {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached QG.entry_call start Yjd block ->lreach Yjd block site caller ->
YJ site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start YiN rows ->
lreach YiN rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->
Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yo rows top ->
Yo caller mark ->w2n top<=w2n mark<=w2n Yy ->
(forall head en last ret i,reached YiN rows YeU head ->Yal tx_guard head=true ->
Ya head(strlit "i")(n2w i) ->i<n ->reached Yd1(dec_clock head)Yar en ->
Ya en(strlit "index")(n2w i) ->evaluate(Yar,en)=(Some(panSem.Return ret),last) ->
Ybwj last mark ->YMt en tx rc mark i ->YMt last tx rc mark(i+1)) /\
(forall head last,reached YiN rows YeU head ->Ya head(strlit "i")(n2w 0) ->
evaluate(YeU,head)=(None,last) ->reached YiN rows Ygg last ->lreach Ygg last site caller ->
YMt last tx rc mark n ->YMt caller tx rc mark n).


Definition Ybrj(args:list(exp 64)):=Some args=List.nth_error YZl 0 \/Some args=List.nth_error YZl 1.
Definition Yc8A {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,
reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
select_args[Var Local key;Var Local(strlit "ntx");Var Local root] ->
YJ site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->
Yo caller mark ->w2n arr+16*n<=w2n mark ->Yod caller arr mark n.
Theorem Yg3E select_args input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ydif select_args start ->Yc8A select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in *.
destruct(YgaE input ctxt s0 k block site caller args D Sites At Path Here)
as(source & rows & tx & rc & n & top & Pub & Rows & Trail & Tx & Rc & N & _ & _ & Size & Left & Right & Cap & Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ Rows)as C.
assert(C0:code caller=Yi)by exact(YcV _ _ _ _ C Trail).
destruct(YerL rows caller site args top C0 Trail Here Heap Cap)as(mark' & H & Bounds).
unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(Same:n=count).
{ unfold Ya in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process & Post).
destruct(YBI Yd3c(strlit "build_mpt_indexed")YiN(Seq YeU Ygg)rows caller site args eq_refl Trail Here)as(head & Prefix & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial(seq_left_run YeU Ygg head))as Loop.
destruct(Ydvd head caller YeU Ygg site args ltac:(change(~In args[]);auto)Rest Here)as(last & Run & _ & Tail).
pose proof(Ycxm start head M(Yn _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:Ya head(strlit "ntx")(n2w n)).
{ unfold Ya in *;rewrite <-(YiQ(strlit "ntx") (Seq YeU Ygg)head site caller eq_refl Rest);exact N. }
assert(Final:YMt last tx rc mark n).
{ apply(YhOh YiN rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(YhQE last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YN _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(Yn _ _ _ _ _ _ Site(active_transaction_iteration u Active))as R.
apply(Yino input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap
(Yn _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A & B).
destruct Choices as[(-> & _)|(-> & _)];unfold Ya in *;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as <-;assumption.
Qed.
Theorem YiFp input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ydif Ybrj start ->Ycmq start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(Yg3E Ybrj input ctxt s0 k D Sites Updates
block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End Qa9m.

Module Qbc8.
Import Q92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Import Qbq1 Qbq2 Qbq3 Qtr QaM Ql7 QaD3 Qa2V Qbq4 QaWG QaMN.
Import QbfL QFT QPX QbCB Qmb Q2j QaH Qay Qa5.
Import Qa79 Qbv8 Qbv9 QdP Qo4.
Import Qa9m QRD Qab.
Definition YdV0 {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached QG.entry_call start Yjd block ->lreach Yjd block site caller ->
YJ site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start YiN rows ->
lreach YiN rows site caller ->Ya caller(strlit "txs")tx ->Ya caller(strlit "rcs")rc ->
Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->Yo rows top ->
Yo caller mark ->w2n top<=w2n mark<=w2n Yy ->
(forall head en last ret i,reached YiN rows YeU head ->Yal tx_guard head=true ->
Ya head(strlit "i")(n2w i) ->i<n ->reached Yd1(dec_clock head)Yar en ->
Ya en(strlit "index")(n2w i) ->evaluate(Yar,en)=(Some(panSem.Return ret),last) ->
Ybwj last mark ->YdNB en tx rc mark i /\YeTv en tx rc mark i) /\
(forall head last,reached YiN rows YeU head ->Ya head(strlit "i")(n2w 0) ->
evaluate(YeU,head)=(None,last) ->reached YiN rows Ygg last ->lreach Ygg last site caller ->
YMt last tx rc mark n ->YMt caller tx rc mark n).
Definition YhD7 {F}(start:state 64 F):=YdV0 Ybrj start.
Theorem Yg3D {F} select_args(start:state 64 F):
mapped start ->YdV0 select_args start ->Ydif select_args start.
Proof.
intros M Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound.
destruct(Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound)as(Step & Post).
split;[|exact Post];intros head en last ret i H Active Index Small Body Ix Run Room Pair.
destruct(Step head en last ret i H Active Index Small Body Ix Run Room)as(Layout & Frame).
pose proof(Yn _ _ _ _ _ _ Rows H)as AtHead.
pose proof(Yn _ _ _ _ _ _ AtHead(active_transaction_iteration head Active))as AtIter.
exact(YkhO en last ret tx rc mark i
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtIter Body))Ix Layout Frame Pair Run).
Qed.

Theorem YjbJ {F}(start:state 64 F):
mapped start ->YhD7 start ->Ydif Ybrj start.
Proof. exact(Yg3D Ybrj start). Qed.
End Qbc8.

Module Qdmj.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QauC.
Import Qa3V QbN.
Import Qcp1 Qafr QDv QawH.
Import QYD.
Theorem Yh2g {F}(start:state 64 F):
mapped start ->
(forall st ls rt,reached QG.entry_call start indexed_set_call st ->
QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt ->YaZ5(set_locals ls(dec_clock st))) ->
Ycd2 start ->forall st,reached QG.entry_call start setter_body st ->YaZ5 st.
Proof.
intros M Indexed Witness st Site.
destruct setter_call_origins as(Decl & Parents).
destruct(Ygb _ _ _ Decl Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];[|discriminate No].
lazymatch type of Seen with reached _ _ ?stmt _=>
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen(eq_refl:Ybcf(strlit "mpt_set")stmt=true))as Member;
pose proof(proj1(List.forallb_forall _ _) (proj1 all_setter_call_classes)stmt Member)as Class;
apply Bool.orb_true_iff in Class as[Idx|Other]end.
- pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Idx)as In;rewrite(proj2 all_setter_call_classes)in In.
destruct In as[Eq|[]];injection Eq as K Args;subst.
exact(Indexed u ls rt Seen Enter).
- lazymatch type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>
destruct args as[|x[|a[|b[|c[|d rest]]]]];try discriminate Other;
destruct x;try discriminate Other;destruct v;try discriminate Other;destruct rest;try discriminate Other;
cbn[YfjS]in Other;apply Bool.orb_true_iff in Other as[Oh|Oh];apply bool_decide_spec in Oh;
destruct(Witness kind m a b c d u ltac:(auto)Seen)as(h & H & Own);
exact(YfzG u h _ a b c d ls rt(YN _ _(proj1 M)_ _ Seen)H Own Enter)end.
Qed.
End Qdmj.

Module Qb8Z.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14.
Import QaVU Qb1W QboM Qai.

Import Qf6 Qau Qaj Qad QaM Qa30 Qgc QbFS Qbjs Qfh Qak5 Qa3Z QwB Qdz.
Import QaUs QanQ QQ.
Import Qcp1 QbfK QN8 Qa78 Qcqt QUO QOc Qa3V Qaj7 QbI4 QLd QapS QeF.
Definition Ybt6 {F}(start s:state 64 F):Prop:=exists h arr n,
Ya s(strlit "m")h /\YHr s h /\Ya s(strlit "slice_arr")arr /\Ya s(strlit "n")(n2w n) /\
n<=2^32 /\w2n arr+16*n<=w2n h /\Yod s arr h n /\(0<n ->Y0q start arr).

Theorem YgLL input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall init,reached QG.entry_call start Yawf init ->Ybt6 start init) ->
forall s,reached QG.entry_call start Yur s ->Ybt6 start s.
Proof.
intros D start Init s Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
remember(clock start-clock s)as fuel eqn:T;revert s Site T.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct indexed_loop_sites as((Dispatch & Parents) & Sites & Route).
destruct(Ygb _ _ _ Dispatch Parents QG.entry_call start s Yur(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _(proj1 M)At Marked)as In;rewrite Sites in In;destruct In as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(Ye9 _ _ _ _ _ _ Route(proj1 M)At)as(init & Hit & q & en & [= <-] & Decl & _ & <-).
destruct(Init init Hit)as(h & arr & count & H & Tree & A & N & Cap & Room & Values & Key).
inversion Decl;subst;exists h,arr,count;split;[|split;[exact Tree|split;[|split;[|exact(conj Cap(conj Room(conj Values Key)))]]]];
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
- inversion Edge;subst.
assert(Run:evaluate(YkH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YFQ YkH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaH _ _ _ _ At)as C.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(h & arr & count & H & Tree & A & N & Cap & Room & Values & Key).
assert(Row:reached QG.entry_call start YkH(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
match goal with G:eval before _=Some(ValWord w),NZ:w<>n2w 0 |- _=>destruct(lower_true before _ _ _ G NZ)as(ix & up & Ix & U & Lt)end.
change(FLOOKUP(locals before)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya before(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(Ybtc start(dec_clock before)YkH M B eq_refl Row)as(key & K & Kr & _).
destruct(Ycpx input ctxt s0 k D(dec_clock before)s h arr count(w2n ix)Row H Tree A N Iw Lt Cap Room Values
(ex_intro _ key(conj Kr(Key ltac:(lia)key K)))Run)as(Tu & Vu).
exists h,arr,count;split;[|split;[exact Tu|split;[|split;[|exact(conj Cap(conj Room(conj Vu Key)))]]]];
unfold Ya;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(Ybl key YkH eq_refl _ _ _ Run Logic.I);assumption end.
Qed.
Theorem Yjao input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall init,reached QG.entry_call start Yawf init ->Ybt6 start init) ->
forall st ls rt,reached QG.entry_call start indexed_set_call st ->
QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt ->YaZ5(set_locals ls(dec_clock st)).
Proof.
intros D start Init st ls rt Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _ index_encoder_path(proj1 M)Site)as(row & Row & Path).
destruct(Yks _ _ _ _ _ index_loop_parents(proj1 M)Row eq_refl)as(head & At & Edge).
destruct(YgLL input ctxt s0 k D Init head At)as(h & arr & n & H & Tree & _).
exact(Yi99 start head row st h ls rt M(Yad _ _ _ D)At H
(Yi9Y head h(Yjai head h(structural_typed_handle head h Tree)))Edge Path Enter).
Qed.
End Qb8Z.

Module QbSc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaYD QcDE QcDG QaUs QbFR Qgc Qf6 Qad Qae QcF QG Qa3 QJ Qao Qaf QT QN QU Qau Qaj Qai Qac QbFY Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:
code s=Yi ->
QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->
Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(YpR s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import QN8 Qa78 QNm Qb8S Qbv6 QbyX Qa35 QdB QdC QcB QQ.
Import QaMN QaAc QHc Qbk QC9 Qdj Qaj QcF Qf6.
Import QaU.
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Theorem Ycfp input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Yajx start ->
forall entry,reached QG.entry_call start builder entry ->YaNN start entry.
Proof.
intros D start Sites Exec entry At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YgLk start entry(proj1 M)At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:Ybok start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YgaL input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YeAI input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(Yfx2 start c xs ls(YcV _ _ _ _(YN _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
exists mark,arr,n;split;[exact Fields|split;[|exact Cap]].
intros Pos key K;destruct(Order Pos)as[Before|Bound];[|exact(Bound key K)].
destruct index_row_after_init_checks as(Closed & Init & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Ye0 Yd6 YcTV Yc0s builder=false)At)
as(p & st & Mark & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcI9 input ctxt s0 k st builder entry D Reach Sub)as(actual & bs & Key & Bs & Earlier).
change(FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord actual))in Key.
rewrite K in Key;injection Key as <-. destruct Table as(record & tab & B & _ & _ & First & Last & _).
rewrite Bs in B;injection B as <-;lia.
- rewrite Eq;exact(Exec u q c xs ls To Lex Here Enter A).
Qed.
End QbSc.

Module QcVJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcDF Qa3Z QbWs Qgc Qf6 Qad Qa30 QaUs QaVU QOc QcF QamS QapS Qdw Qo5 Qfk Qam QG QJ Qd9 Qaf Qaa Qao Qa3 QU QT QN Qaj QcB Qau Qai Qan QQ QaP Qaj7 QHX Qae QJE QbI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb8Z QbSc QN8 QaMN QaZ Qbz Qdj QbI4 QeF QDv.
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Local Example index_prefix:unique_route[binding_tail;binding_tail]Yf8X builder Yawf.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YfOP input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Yajx start ->
forall init,reached QG.entry_call start Yawf init ->Ybt6 start init.
Proof.
intros D start Sites Exec init At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _ index_prefix(proj1 M)At)
as(entry & Visit & q & en & [= <-] & Mark & p & u & [= <-] & New & _ & <-).
destruct(Ycfp input ctxt s0 k D Sites Exec entry Visit)as(mark & arr & n & Fields & Order & Fit).
pose proof Fields as(Hp & _);pose proof(YN _ _(proj1 M)_ _ Visit)as C.
pose proof(Ye5 _ _ _ _ C Mark)as Code.
destruct(YoS _ _ _ _ _ _ _ _ _ _ index_prefix C Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(YoS _ _ _ _ _ _ _ _ _ _ installed_index_init Code New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(YpR st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of At with reached _ _ _ ?st=>set(u:=st)in * end.
destruct(Yb7H start u M(Yad _ _ _ D)At)as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals u)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory u a=memory entry a)by(intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia).
destruct(YcXF entry u mark arr n Fields Keys Old)as(Arr & N & V).
destruct Fields as(_ & _ & _ & Small & Space & _).
exists mark,arr,n;split;[exact H|split;[|exact(conj Arr(conj N(conj Small(conj Space(conj V Order)))))]].
apply(YaBY u mark(YbYk u mark Owned));exact(YcPe u mark Owned).
Qed.
End QcVJ.

Module Qbjw.
Import Base.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qdmj Qb8Z QcVJ QaMN QcB QG Qaa QJ QDv QYD QawH QQ Qau Qaj QN QT Qpk.
Import QpS.
Local Opaque guestAst evaluate Yi.
Theorem Yga7 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Yajx start ->Ycd2 start ->
forall st,reached QG.entry_call start setter_body st ->YaZ5 st.
Proof.
intros D start Sites Exec Witness st Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(Yh2g start M
(Yjao input ctxt s0 k D(YfOP input ctxt s0 k D Sites Exec))Witness st Site).
Qed.
End Qbjw.

Module Qji.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Local Opaque guestAst Yi evaluate.
Import QvP QEy QxT Qaf.
Import Qzx Qcz QjZ QlA QvJ Q7Q QaC QY.
Import alignment.
Import Parameters.
Import QML.
Import QcL Qai QdC QbG QbRM Qah7.

Import QCC QMl QcY Qeh Qkc Qok QaN Qky QcB Qaj Qau Qq1.
Import SourceSemantics.

Import Qlg QgS QbA.
Definition YaEJ {F}(start:state 64 F):=forall lower,
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall s,lower<=clock s+1 -> reached QG.entry_call start Yavm s ->exists n,Yys 1 s=Some n.
Lemma YaRO {F}(s:state 64 F)n:Yys 1 s=Some n ->YmQ s.
Proof.
unfold Yys,YaS2;intro H.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate H;
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate H.
cbn[read_frames]in H;destruct(bool_decide(Y8(memory s)rec 16=n2w 0))eqn:K;try discriminate H.
apply bool_decide_spec in K;exists ev,rec;split;[exact E|split;[exact R|]].
unfold Yj;rewrite <-K;apply loaded_word.
Qed.



Import QFR.
End Qji.

Module QcgS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QbY QaS Qhp ProtectedGlobal QdK.
Import Qa3O Qjv Qs0 Qwm.
Import QbqH QfC Qlb QcI Qdg Qct QiB QcA Qax Qau.
Import QbL QxJ Qab Qbi.
Import Qf1 Qmq QamF QkY QahC Qne Qbc Qac.
Lemma YfMP {F}(s u:state 64 F)name n tail hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
reached(DecCall name One(strlit "alloc")[Const n]tail)s Ygc u ->
exists d,reached tail d Ygc u /\memory d=memory s /\Ya d name hp /\
Yo d(Yaa hp n) /\w2n hp+w2n n<=w2n(Yaa hp n)<=w2n Yy /\code d=Yi.
Proof.
intros C Hp Hi Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?b ?st _ _=>exact(decoder_excluded b st u C(Yeh _ _ YchU _ _ _ _ _ _ C En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Lookup & _)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite C in Lookup.
destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)as(m & [= <-] & Narg & ->).
lazymatch goal with B:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
destruct(YdK en fin n rv C Narg B)as(p & At & Room & Bound & -> & Mem & G);
assert(Cf:code fin=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C))end.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as <-.
eexists;split;[exact More|split;[exact Mem|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split;[unfold Yo;cbn[globals set_var set_locals];rewrite G,FLOOKUP_UPDATE;reflexivity|auto]]]].
Qed.
Lemma YfMV {F}(s u:state 64 F)name sh e tail:
reached(Dec name sh e tail)s Ygc u ->exists d,reached tail d Ygc u /\Yl d=Yl s.
Proof.
intro Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst;eexists;split;[exact More|reflexivity].
Qed.
Lemma YgbF {F}(s u:state 64 F): code s=Yi ->reached(Seq Ygc Yns)s Ygc u ->s=u.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- destruct(Ya5 _ _ _ _ More)as[(_ & ->)|(q & z2 & Edge2 & Rest)];[reflexivity|];inversion Edge2;subst.
+ lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of Rest with reached ?b ?st _ _=>exact(decoder_excluded b st u C(Yeh _ _ YchU _ _ _ _ _ _ C En eq_refl)Rest)end end.
+ exfalso;eapply decoder_excluded;[eapply YN;[exact C|eapply reached_child;[apply reached_root|exact Edge2]]|exact(eq_refl:excludes_site YL9 Yl9 YaGx=true)|exact Rest].
- exfalso;eapply decoder_excluded;[eapply YN;[exact C|eapply reached_child;[apply reached_root|exact Edge]]|exact(eq_refl:excludes_site YL9 Yl9 Yns=true)|exact More].
Qed.

Theorem Ykce {F}(s u:state 64 F)addr:
code s=Yi ->YaG(w2n addr+8)(globals s) ->reached YBU s Ygc u ->
memory u addr=memory s addr /\YaG(w2n addr+8)(globals u).
Proof.
intros C(hp & H & Low & Hi)Path.
destruct(YfMP s u _ _ _ hp C H Hi Path)as(b & B & Mb & _ & Hb & Lb & Cb).
destruct(YfMP b u _ _ _ _ Cb Hb(proj2 Lb)B)as(d & D & Md & Z & Hd & Ld & CodeAtCall).
destruct Lb as(Rb & CapB);destruct Ld as(Rd & CapD);change(w2n hp+256<=w2n(Yaa hp(n2w 256)))in Rb;change(w2n(Yaa hp(n2w 256))+32<=w2n(Yaa(Yaa hp(n2w 256))(n2w 32)))in Rd.
change(reached(Seq Ybpf(Dec(strlit "si")One(Const(n2w 0))(Dec(strlit "err_code")One(Const(n2w 0))(Seq Ygc Yns))))d Ygc u)in D.
destruct(Ya5 _ _ _ _ D)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- exfalso;eapply decoder_excluded;[exact CodeAtCall|exact(eq_refl:excludes_site YL9 Yl9 Ybpf=true)|exact More].
- lazymatch goal with E:evaluate(Ybpf,d)=(None,?m) |- _=>
destruct(YNX d m(Var Local(strlit "z32")) (Const(n2w 32))_ 32 CodeAtCall Z eq_refl ltac:(vm_compute;reflexivity)ltac:(eapply N.le_trans;[exact Rd|apply N.lt_le_incl,w2n_lt])E)as(_ & Gz & Mem);
assert(Cz:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ E)CodeAtCall))end.
destruct(YfMV _ _ _ _ _ _ More)as(x & X & Fx).
destruct(YfMV _ _ _ _ _ _ X)as(y & Y & Fy).
assert(Cy:code y=Yi)by(exact(eq_trans(f_equal(@code 64 F)Fy)(eq_trans(f_equal(@code 64 F)Fx)Cz))).
destruct(YgbF y u Cy Y).
pose proof(eq_trans(f_equal(@memory 64 F)Fy)(f_equal(@memory 64 F)Fx))as My.
pose proof(eq_trans(f_equal(@globals 64 F)Fy)(f_equal(@globals 64 F)Fx))as Gy.
change(memory y=memory z)in My;change(globals y=globals z)in Gy;split.
+ rewrite My,Mem by(left;lia);rewrite Md,Mb;reflexivity.
+ rewrite Gy,Gz;eexists;split;[exact Hd|lia].
Qed.
End QcgS.

Module QcVK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import QahC Qcfr Qb7X Qf1 Qbi.
Import QamF QcgS.
Definition YbGb(p:prog 64):=forall F root(start s u:state 64 F),code start=Yi ->reached root start p s ->reached p s Ygc u ->reached root start(Seq Ygc Yns)u.
Lemma Yjfs a b:excludes_site YL9 Yl9 a=true ->YbGb b ->YbGb(Seq a b).
Proof.
intros X B F root start s u C At Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(decoder_excluded _ _ _(YN _ _ C _ _ At)X T)|].
eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma Yjfq k sh e b:YbGb b ->YbGb(Dec k sh e b).
Proof.
intros B F root start s u C At Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|].
inversion E;subst;eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma Yjfp k sh args b:YbGb b ->YbGb(DecCall k sh(strlit "alloc")args b).
Proof.
intros B F root start s u C At Path;pose proof(YN _ _ C _ _ At)as Cs.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|];inversion E;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of T with reached ?body ?en _ _=>exact(decoder_excluded body en u Cs(Yeh _ _ YchU _ _ _ _ _ _ Cs En eq_refl)T)end end.
- eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma Yjfr:YbGb(Seq Ygc Yns).
Proof. intros F root start s u C At Path;rewrite <-(YgbF s u(YN _ _ C _ _ At)Path);exact At. Qed.
Lemma YjBh:YbGb(Yh guestFn_main).
Proof. repeat first[exact Yjfr|apply Yjfs;[reflexivity|]|apply Yjfp|apply Yjfq]. Qed.
Theorem YgLu {F}(start d c:state 64 F):
code start=Yi ->reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached QG.entry_call start Yns c.
Proof.
intros C At Run;destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(R:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
eapply reached_child;[eapply YjBh;[exact C|exact R|exact Tail]|apply seq_right_run;exact Run].
Qed.
End QcVK.

Module Qbq5.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Import Qf1 Qan QU QhV Qez Qdb Qdy QeA.
Import Qc1.
Import Qef QBu.
Import QpX.
Definition Yuc(p:prog 64):=List.existsb(fun k=>Yaub k p)Ytp.
Lemma YP5 {F} a b(s u:state 64 F)p:Yuc p=true ->List.forallb(YaE Yuc YFF)(functions guestAst)=true ->code s=Yi ->
Yuc(Seq a b)=false ->excludes_site Yuc YFF a=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros Mark Early C Off Clean Path.
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YiOT {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->
Yuc p=true ->reached QG.entry_call start p u ->
exists buf,FLOOKUP(globals u)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals u).
Proof.
intros M Base Mark Path.
assert(Early:List.forallb(YaE Yuc YFF)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[rewrite <-Bad in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YP5 Yf2 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YP5 Ymg _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YP5 YmB _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YP5 mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YP5 YBP _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals e)).
{ destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcpE(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:YjF(Ykk(w2n buf+64))u).
{ refine(Ym0 YDO e(w2n buf+64)Ce _ Yuc ltac:(vm_compute;reflexivity)Marks Writes Floor p u T5 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qbq5.

Module QbSd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.
Import QpX Qbq5.
Example fork_sponge_checks:
forallb(YaE Yuc YIr)(functions guestAst)=true /\
forallb(YaE Yuc writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YecN {F} a b(s dest:state 64 F)p:
code s=Yi ->Yuc(Seq a b)=false ->excludes_site Yuc YIr a=true ->Yuc p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 fork_sponge_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YiOU {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Yuc p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YecN Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YecN Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YecN YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF)Cc _ Yuc(proj2 fork_sponge_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QbSd.

Module Qdmk.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Import Qf1 Qan QU QhV Qez Qdb Qdy QeA.
Import Qc1.
Import Qef QBu.
Import QpX.
Import Qbq5 QanQ QbIY.
Theorem YiO1 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->Yuc p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaG(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaE Yuc YFF)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YP5 Yf2 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YP5 Ymg _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YP5 YmB _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YP5 mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YP5 YBP _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7B d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable Yuc ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qdmk.

Module QcgT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import Qdmk Qf6.
Theorem YkNX {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall hdr,Yw9 start hdr ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
destruct(YiO1 start u _ M B Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold Yo in H;rewrite H in NH;injection NH as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intro hdr;right;intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End QcgT.

Module QaWH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import QhV QiO.
Definition Ylwy k:=keeps_key YaD YsQ(Seq(Yk2 k 24)(YaeH k)).
Example target_allocation_nibble_checks:forallb Ylwy Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc6o {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists ptr nib,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)YaD=Some(ValWord nib) /\aligned 3 ptr /\w2n nib+64<=w2n ptr /\w2n YF<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
destruct(YiOT start u _ M B Chosen Reach)as(nib & Nib & nbase & NH & NLo & _).
destruct(YiOU start u _ M B Chosen Reach)as(sbase & SH & SLo & _).
unfold Yo in H;rewrite H in NH,SH;injection NH as <-;injection SH as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,nib;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split].
- pose proof((proj1(forallb_forall _ _))target_allocation_nibble_checks key Member)as Q.
rewrite(Yao _ _(proj1 nibble_key_checked) (_,u) (proj1 Mu)Q _ _ Body);exact Nib.
- exact(conj Al(conj NLo SLo)).
Qed.
End QaWH.

Module Qcq6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YeWl {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
reached QG.entry_call start YBU last /\Yl last=Yl v /\reached YBU last sys s /\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(YahO _ _ 13 YoD main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(YaEp 13 YoD main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y3m YBU)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y3m _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y3m,x)=(None,_) |- _=>destruct(YcW x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(Yzv,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(reached_child _ _ _ _ _ _ From Edge)|split;[exact Frame|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]]].
Qed.
End Qcq6.

Module Qcq7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import QFQ.
Import Qbk Qe8 QayH.
Import Qey Qfa QpR.
Definition YbRm(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->YHq p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached Yns c p u.
Lemma YlsW a b:YHq(Seq a b)=false ->excludes_site YHq YUQ a=true ->
YbRm b ->YbRm(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YlsU k sh e b:YbRm b ->YbRm(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YlsT k sh args b:YHq(DecCall k sh(strlit "alloc")args b)=false ->
YbRm b ->YbRm(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _(proj1 header_excludes_system)_ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _(proj1 header_excludes_system)q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma YlsV:YbRm(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem Ykcd:YbRm YBU.
Proof. repeat first[exact YlsV|apply YlsW;[reflexivity|reflexivity|]|apply YlsT;[reflexivity|]|apply YlsU]. Qed.
End Qcq7.

Module Qcq8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qark QaqH Qa1I Qyj.
Import QcUW QcC6.
End Qcq8.

Module Qdml.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import Qa1I.
Import QalB.
Definition YdYE {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaG(w2n scratch+64)(globals s).
Theorem Yjd2 {F}(s t:state 64 F)ret:mapped s ->YdYE s ->
evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->YdYE t.
Proof.
intros M(old & S & hp & H & Gap & Fit)E.
change(evaluate(Seq Ybzo(Seq(Yk2(strlit "ssz_len_chunk")32)(Seq(Yk2(strlit "ssz_offs")64)YbQF)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ybzo,s))as[r a]eqn:Guard in E.
pose proof(Ydf _(YbP 2)Ybzo eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YP _ _ _ _ Guard M)as Ma;destruct(YaB(Yk2(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b & First & E1).
destruct(YaB(Yk2(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c & Second & Tail).
destruct(Yr6 a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1 & Hi1 & _ & G1).
set(scratch:=Yaa hp(n2w 32))in *;pose proof(YP _ _ _ _ First Ma)as Mb.
destruct(Yr6 b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2 & Hi2 & _ & G2).
pose proof(YP _ _ _ _ Second Mb)as Mc.
assert(Floor:YaG(w2n scratch+64)(globals c))by(exists(Yaa scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yao _ _ Yg9I(YbQF,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(Yp8 _(Ytr _)YK9(YazF _)YbQF eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qdml.

Module Qdmm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QalB Qaku Qf1 Qdy QkY.
Import Qdml Qdj Qbq5 QahC Qcs QhV.
Theorem YiO3 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->
Yuc p=true ->reached QG.entry_call s p u ->YdYE u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaE Yuc YFF)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YP5 Yf2 _ entry u p Mark Early C eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YP5 Ymg _ a u p Mark Early Ca eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YP5 YmB _ b u p Mark Early Cb eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YP5 YdYH Yab8 c u p Mark Early Cc eq_refl eq_refl T3)as(d & SSZ & T4).
destruct workspace_path_checks as(_ & Pre & Post & PostSafe & Ex & NoInit & Marks & Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(YmB,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(Ymg,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(Yf2,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Y8z entry a b c M Base Mem Sha Sponge)as(hp & Hp & Lo & Hi).
assert(Old:YdYE c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(64<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbI _ _ _ _ _ SSZ Logic.I)as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YP _ _ _ _ Sponge(YP _ _ _ _ Sha(YP _ _ _ _ Mem M)))).
destruct(Yjd2(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yam _ _ Post Yab8 d p u Cz PostSafe T4));exact Sc|].
refine(Ym0 Yab8 d(w2n scratch+64)Cz _ Yuc ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yab8 d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qdmm.

Module Qcq9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import Qdmm QahC.
Definition target_ssz_check k:=keeps_key(strlit "ssz_offs")Ycfg(Seq(Yk2 k 24)(YaeH k)).
Example target_ssz_checks:forallb target_ssz_check Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkN1 {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord scratch) /\w2n scratch+64<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
destruct(YiO3 start u _ M B Zero Chosen Reach)as(scratch & Word & hs & NH & Bound & _).
unfold Yo in H;rewrite H in NH;injection NH as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct workspace_path_checks as(_ & _ & ClosedSSZ & _).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yao _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qcq9.

Module QcVL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM QaQj Qkx.
Import QcUV.
Definition YdaH input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,memory entry addr=cell /\reached QG.entry_call start YayG entry /\
evaluate(YayG,entry)=(Some(panSem.Return ret),last) /\memory final=memory last /\
Ya entry(strlit "p")base /\Ya entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo entry si /\
YaBS entry base input 0(Yyj input) /\
w2n scratch+32<=w2n base /\w2n base+Yyj input+8<=w2n si /\w2n si<=w2n Yy /\Yyj input<=134217712.
Theorem YkQx input(start s t:state 64 HostMemory)base scratch addr ret:
mapped start ->reached QG.entry_call start YXM s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->
be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(YXM,s)=(Some(panSem.Return ret),t) ->
YdaH input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Low Below Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YkNC input base addr en z val C Hp Fit Below Al Oracle Host Dom Call)as Keep end.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YgVX input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Yb1r input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> & Size & Hnew & Space & Limit & Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact Keep|];split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End QcVL.

Module Qcra.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import QbFu QbvN QaQj Qkx.
Import QNI QcVL QcC6.
Theorem YiY6 input(start s t:state 64 HostMemory)base scratch addr ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
YdaH input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Gap Below Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaB Y6e YXM s t ret eq_refl E)as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start YXM a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
rewrite <-(Yi7h s a scratch addr(proj1 Ms)Sc Gap Pre).
exact(YkQx input start a t base scratch addr ret M Ra ltac:(unfold Yo;rewrite(YaOB s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(YaOB s a _(proj1 Ms)Pre);exact Sc)ltac:(lia)Below Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YjBf input(start s t:state 64 HostMemory)base scratch addr:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(Ygc,s)=(None,t) ->
YdaH input start t base scratch addr(memory s addr).
Proof.
intros M Site Hp Sc Gap Below Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(YiY6 input start en u base scratch addr rv M At Hp Sc Gap Below Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
Theorem Yjg1 input ctxt s0 k s t base scratch addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->
YdaH input(set_clock k s0)t base scratch addr(memory s addr).
Proof.
intros D At Run Hp Sc Gap Below;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & Fit & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybq5 _ _ _ D))).
exact(YjBf input start s t base scratch addr M At Hp Sc Gap Below Fit(YfMq _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run).
Qed.
End Qcra.

Module QcgU.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae Qab.
Import QcVL.
Definition YeZ4 input(start final:state 64 HostMemory)base scratch addr(cell:word_lab 64):=
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in let np:=(base+n2w 18)%w in
exists b z n ret,memory b addr=cell /\reached QG.entry_call start Y1X b /\
evaluate(Y1X,b)=(Some(panSem.Return ret),z) /\memory final=memory z /\
Ya b(strlit "np")np /\Ya b(strlit "nlen")n /\Ya b(strlit "si")si /\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo b pl /\
w2n np+w2n n<=w2n si /\w2n scratch+32<=w2n np /\w2n si+96<=w2n pl /\w2n pl<=w2n Yy /\
YaBS b np input 18(w2n n).
Theorem YimT input(start final:state 64 HostMemory)base scratch addr cell:
mapped start ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->YdaH input start final base scratch addr cell ->YPD input=62 /\YeZ4 input start final base scratch addr cell.

Proof.
intros M AddrLo AddrHi(en & last & ret & Incoming & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
set(n:=n2w(LENGTH input):word 64)in *;change(Yyj input)with(w2n n)in *.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite <- (n2w_w2n n)at 1;apply Yq;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yeho input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)
as(First & outer & R1 & E1 & G1 & P1 & N1 & Fit1 & Cells1).
destruct(Ygwy start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc)ltac:(unfold Yo in *;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)
as(alloc & done1 & wit & R2 & E2 & M1 & G2 & P2 & O & W & Fit2 & Cells2).
destruct(YfpU start alloc done1 scratch(base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yo in *;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)
as(b & done2 & R3 & E3 & M2 & G3 & SiRoom & Hi & Si & Np & Nlen & Min & Cells3).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yq;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaBS b(base+n2w 18)%w input(Y1Y input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yq;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j /\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j /\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(YfCq input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[rewrite Cells3,Cells2,Cells1 by(try lia;intro Eq;apply(f_equal w2n)in Eq;rewrite ?Yq in Eq by lia;lia);exact Incoming|];split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yo;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
End QcgU.

Module Qdmn.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Import Qf1 Qan QU QhV Qez Qdb Qdy QeA.
Import Qc1.
Import Qef QBu.
Import QpX.
Import Qbq5 QanQ QbIY.
Theorem YiO0 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->Yuc p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaG(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(YaE Yuc YFF)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YP5 Yf2 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YP5 Ymg _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YP5 YmB _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YP5 mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YP5 YBP _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7C d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable Yuc ltac:(vm_compute;reflexivity)p u T5 Mark)as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qdmn.

Module Qdmo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import Qdmn Qdj Qf6.
Theorem YkNZ {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
destruct(YiO0 start u _ M B Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold Yo in H;rewrite H in NH;injection NH as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End Qdmo.

Module Qaby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QcgT Qf6 QaS QbvY QaWH Qan Qcs QaJE.
Theorem Ycfw {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->
List.In key Ytp ->
exists p last nib, (forall hdr,Yw9 start hdr p) /\ FLOOKUP(globals last)YaD=Some(ValWord nib) /\ w2n nib+64<=w2n p /\ w2n YF<=w2n p /\ YaG(w2n p+24)(globals last) /\ reached YBU last sys s /\ FLOOKUP(globals s)key=Some(ValWord p) /\
forall q probe,reached QG.entry_call start q probe ->memory probe p=memory last p ->YPk probe p.
Proof.
intros M Base Site K;destruct(Ydb6 start s(proj1 M)Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(YgWj start u v key ret K M Base At Run)as(p & hi & Ptr & Al & Fit & Bytes & Flag).
destruct(Yc6o start u v key ret K M Base At Run)as(q & nib & Q & Nib & _ & Lo & Sp).
rewrite Ptr in Q;injection Q as <-.
destruct(YdSM start u v key ret K M Base At Run)as(q & Q & _ & Room).
rewrite Ptr in Q;injection Q as <-.
pose proof(f_equal(@globals 64 F)Frame:globals last=globals v)as G.
destruct(YkNX start u v key ret K M Base At Run)as(q & Q & Ordered).
rewrite Ptr in Q;injection Q as <-.
exists p,last,nib;split;[exact Ordered|];rewrite G;split;[exact Nib|split;[exact Lo|split;[exact Sp|split;[exact Room|]]]];split;[exact From|split].
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals last=globals v);exact Ptr. }
intros q probe Visit Kept;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YgFg v probe p hi Al Fit(YN _ _(proj1 M)_ _ Visit));[| | |exact Bytes|exact Flag].
- rewrite D,(YbN _ _ _ _ At),(YbN _ _ _ _ Visit);reflexivity.
- rewrite B,(QNI.reached_byte_order _ _ _ _ At),(QNI.reached_byte_order _ _ _ _ Visit);reflexivity.
- rewrite Kept;exact(f_equal(fun z:state 64 F=>memory z p)Frame).
Qed.


Corollary Y4T {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->
Ya s(strlit "target")ptr ->
exists last nib, (forall hdr,Yw9 start hdr ptr) /\ FLOOKUP(globals last)YaD=Some(ValWord nib) /\ w2n nib+64<=w2n ptr /\ w2n YF<=w2n ptr /\ YaG(w2n ptr+24)(globals last) /\ reached YBU last sys s /\
forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory last ptr ->YPk probe ptr.
Proof.
intros M Base Site Target;destruct(YaSc start s ptr(proj1 M)Site Target)as(k & Member & Global).
destruct(Ycfw start s k M Base Site Member)as(p & last & nib & Ordered & Nib & Lo & Sp & Room & Path & Ptr & Read).
rewrite Global in Ptr;injection Ptr as <-;exists last,nib;auto 10.
Qed.
End Qaby.

Module QcVM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QcgT Qf6 QaS QbvY QaWH Qan Qcs QaJE.
Import Qab Qaj Qcq6 Qcq7 QcgS Qcq8 Qcq9 Qaku QahC QkY Ql9 Qae.
Import SourceSemantics.
Import Qad Qcra QcgU QaRG QbFw QbvN QbFB QNI Qacf.
Import Qdmo Qdj Qaby.
Theorem YhfL {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->
w2n YF<=w2n ptr /\(forall hdr,Yw9 start hdr ptr) /\
(forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr).
Proof.
intros M Base Site Target;destruct(Y4T start s ptr M Base Site Target)as(last & nib & Ordered & _ & _ & Sp & _).
split;[exact Sp|split;[exact Ordered|]].
destruct(YaSc start s ptr(proj1 M)Site Target)as(key & K & Global).
destruct(YeWl start s(proj1 M)Site)as(u & v & rv & post & At & Run & Visit & Frame & From & Cl).
destruct(YkNZ start u v key rv K M Base At Run)as(q & Q & Order).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as <-;exact Order.
Qed.
End QcVM.

Module Qdmp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QalB Qaku Qf1 Qdy QkY.
Import QahC QawF.
Import Qdj Qbq5 Qav2.
Theorem YiO2 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->
Yuc p=true ->reached QG.entry_call s p u ->Ycq7 u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(YaE Yuc YFF)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YP5 Yf2 _ entry u p Mark Early C eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(YP5 Ymg _ a u p Mark Early Ca eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(YP5 YmB _ b u p Mark Early Cb eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(YP5 YdYH Yab8 c u p Mark Early Cc eq_refl eq_refl T3)as(d & SSZ & T4).
destruct workspace_path_checks as(_ & _ & _ & _ & Ex & NoInit & Marks & Pure);destruct length_path_checks as(Pre & Post & PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(YmB,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(Ymg,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(Yf2,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Y8z entry a b c M Base Mem Sha Sponge)as(hp & Hp & Lo & Hi).
assert(Old:Ycq7 c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbI _ _ _ _ _ SSZ Logic.I)as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YP _ _ _ _ Sponge(YP _ _ _ _ Sha(YP _ _ _ _ Mem M)))).
destruct(YgaT(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yam _ _ Post Yab8 d p u Cz PostSafe T4));exact Sc|].
refine(Ym0 Yab8 d(w2n scratch+32)Cz _ Yuc ltac:(vm_compute;reflexivity)Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yab8 d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qdmp.

Module Qdmq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import Qdmp Qav2 QahC.
Definition target_ssz_check k:=keeps_key(strlit "ssz_len_chunk")Ycfg(Seq(Yk2 k 24)(YaeH k)).
Example target_ssz_checks:forallb target_ssz_check Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkN0 {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
destruct(YiO2 start u _ M B Zero Chosen Reach)as(scratch & Word & hs & NH & Bound & _).
unfold Yo in H;rewrite H in NH;injection NH as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct length_path_checks as(_ & ClosedSSZ & _).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(Yao _ _ ClosedSSZ(_,u) (proj1 Mu)Q _ _ Body);exact Word.
Qed.
End Qdmq.

Module Qdmr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QcgT Qf6 QaS QbvY QaWH Qan Qcs QaJE.
Import Qab Qaj Qcq6 Qcq7 QcgS Qcq8 Qcq9 Qaku QahC QkY Ql9 Qae.
Import SourceSemantics.
Import Qdmq Qav2 QawF Qad Qcra QcgU QaRG QbFw QbvN QbFB QNI Qacf.
Theorem Yluf input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->
exists d c base scratch,reached QG.entry_call start Ygc d /\evaluate(Ygc,d)=(None,c) /\
reached Yns c sys s /\Yo d base /\w2n scratch+64<=w2n ptr /\w2n ptr+8<=w2n base /\
(exists buf,FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) /\w2n buf+32<=w2n ptr) /\YeZ4 input start c base scratch ptr(memory d ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory d ptr ->YPk probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(YaSc start s ptr(proj1 M)Site Target)as(key & K & Global).
destruct(YeWl start s(proj1 M)Site)as(u & v & rv & last & At & Run & Visit & Frame & From & Cl).
pose proof(f_equal(@globals 64 _)Frame:globals last=globals v)as G.
pose proof(path_mapped _ _ _ _ M Visit)as Ml.
destruct(Ykcd _ YBU last last s sys Ml(reached_root _ _)From eq_refl)as(d & c & To & Dec & Rest).
pose proof(Yn _ _ _ _ _ _ Visit To)as Rd.
destruct(YgWj start u v key rv K M Base At Run)as(p & hi & Ptr & Al & Fit & Bytes & Flag).
assert(P:p=ptr).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),G,Ptr in Global;now injection Global. }
subst p;destruct(YdSM start u v key rv K M Base At Run)as(q & Q & _ & Floor);rewrite Ptr in Q;injection Q as <-.
destruct(YkN1 start u v key rv K M Base(Yb1c _ _ D)At Run)as(q & scratch & Q & S & Low);rewrite Ptr in Q;injection Q as <-.
assert(Fl:YaG(w2n ptr+8)(globals last))by(rewrite G;destruct Floor as(hp & H & L & F);exists hp;split;[exact H|lia]).
destruct(Ykce last d ptr Cl Fl To)as(Md & hp & Hp & Bnd & _).
destruct workspace_path_checks as(_ & _ & Closed & _).
assert(Sd:FLOOKUP(globals d)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite(proj2(Yam _ _ Closed YBU last Ygc d Cl ltac:(vm_compute;reflexivity)To)),G;exact S).
pose proof(Yjg1 input ctxt s0 k d c hp scratch ptr D Rd Dec Hp Sd ltac:(lia)Bnd)as WB.
destruct(YimT input start c hp scratch ptr(memory d ptr)M ltac:(lia)Bnd WB)as(_ & View).
destruct(YkN0 start u v key rv K M Base(Ygaa _ _ D)At Run)as(q & buf & Q & Buf & Bounds);rewrite Ptr in Q;injection Q as <-.
destruct length_path_checks as(_ & KeepBuf & _).
assert(Dbuf:FLOOKUP(globals d)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(proj2(Yam _ _ KeepBuf YBU last Ygc d Cl ltac:(vm_compute;reflexivity)To)),G;exact Buf).
assert(Cbuf:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(Yao _ _ KeepBuf(Ygc,d) (proj1(path_mapped _ _ _ _ M Rd))eq_refl _ _ Dec);exact Dbuf).
exists d,c,hp,scratch;split;[exact Rd|split;[exact Dec|split;[exact Rest|split;[exact Hp|split;[exact Low|split;[exact Bnd|split;[exists buf;auto|split;[exact View|]]]]]]]].
intros q probe Reach Keep;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(YgFg v probe ptr hi Al Fit(YN _ _(proj1 M)_ _ Reach));[| | |exact Bytes|exact Flag].
- rewrite Dom,(YbN _ _ _ _ At),(YbN _ _ _ _ Reach);reflexivity.
- rewrite Endian,(QNI.reached_byte_order _ _ _ _ At),(QNI.reached_byte_order _ _ _ _ Reach);reflexivity.
- rewrite Keep,Md;exact(f_equal(fun z:state 64 _=>memory z ptr)Frame).
Qed.
End Qdmr.

Module Qdms.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QaeF Qabo QVk Qid Qgk.
Import Q76.
Definition Ybwt keys(p:prog 64):=forall F(s t:state 64 F)pl scratch addr,
mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->YbBa s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t addr=memory s addr.
Lemma payload_protects_upper keys off e:0<off<136 ->Ybwt keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybi _ _ _ _ Put))|].
eapply(Ysh s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybc _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->Ybwt keys(panLang.Store(Yaw1 off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybi _ _ _ _ Put))|].
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Words k InK v V)as(w & ->).
assert(D:eval s(Yaw1 off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold Yaw1;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(YaeB _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->Ybwt keys p.
Proof. intros H F s t pl scratch addr M _ _ _ _ _ E;pose proof(Ydf _(YbP 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs addr)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaP.framed k x=true) ->Ybwt keys x ->Ybwt keys y ->Ybwt keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch addr M P Sc Before Fit W E;destruct(Ya3 _ _ _ _ E)as(u & H & T).
destruct(X F s u pl scratch addr M P Sc Before Fit W H)as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaP.Ybl k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbBa u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch addr(YP _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt & M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->Ybwt(k::keys)body ->
Ybwt keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch addr M P Sc Below Fit W E;destruct(YdH _ _ _ _ _ _ E)as(v & u & Ev & Body & ->).
destruct(Yxb s op args v Ev)as(w & ->).
assert(Wb:YbBa(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch addr M(Yav _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Theorem YjQP:Ybwt[]YeVE.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|
apply payload_protects_upper;lia|
apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|
apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|
apply payload_readonly;vm_compute;reflexivity].
Qed.
End Qdms.

Module Qdmt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QaeF Qabo QVk Qid Qgk.
Import QacT.
Definition YcZv(p:prog 64):=forall F(s t:state 64 F)pl addr ret,mapped s ->Ya s(strlit "pl")pl -> w2n addr<=w2n pl ->
w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Lemma payload_return_base:YcZv(panLang.Return(loc "pl")).
Proof. intros F s t pl addr ret M P Below Fit E;pose proof(Yuw _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as <-;apply YLD in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl addr:mapped s ->Ya s(strlit "pl")pl -> w2n addr<=w2n pl ->0<off<136 ->w2n pl+136<dimword 64 ->
evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl /\memory t addr=memory s addr.
Proof.
intros M P Below O Fit Put;split;[unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact P|].
apply(Ysh s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybc _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->YcZv p ->
YcZv(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl addr ret M P Below Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & End).
destruct(payload_upper_step off e s u pl addr M P Below Off Fit Put)as(Pu & W).
destruct(Tail F u t pl addr ret(YP _ _ _ _ Put M)Pu Below Fit End);split;congruence.
Qed.
Example installed_payload_upper:YcZv YaTa.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Lemma YjQO:YcZv YeQs.
Proof.
intros F s t pl addr ret M P Below Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Rest);destruct(YcM _ _ _ _ _ _ Rest)as(v & Put2 & Bind).
destruct(payload_upper_step 32 _ s u pl addr M P Below ltac:(lia)Fit Put)as(Pu & Wu);pose proof(YP _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl addr Mu Pu Below ltac:(lia)Fit Put2)as(Pv & Wv);pose proof(YP _ _ _ _ Put2 Mu)as Mv.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbZe st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YaTa,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YP _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yav;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl addr ret Mb Pb Below Fit Tail)as(Eq & W).
split;[exact Eq|change(memory last addr=memory s addr);rewrite W;change(memory z addr=memory s addr);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End Qdmt.

Module Qdmu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import Qdms Qdmt Qa2J.
Theorem Yj7b {F}(start s t:state 64 F)pl scratch hp addr ret:mapped start ->
reached QG.entry_call start YaFh s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr<=w2n pl ->Yo s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(YaFh,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgP _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b & last & Path & R & Slots & Run).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YjQP F s pre pl scratch addr Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G & W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yo b hp)by(unfold Yo;rewrite <-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(YAU _ _ _ _ _ _ _ _ _ _ R Run)as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YahT,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YcpQ start st z val hp M Mb Visit Hb ltac:(lia)Call addr ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yav;[discriminate|exact Pb]);destruct(YjQO F bound last2 pl addr ret(path_mapped _ _ _ _ M Rc)P ltac:(lia)Small Body)as(Out & End)end.
destruct(YrI _ _ _ _ _ Path _ _ Run)as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z addr=memory s addr);rewrite Keep;change(memory b addr=memory s addr);rewrite <-Mem;exact W].
Qed.
End Qdmu.

Module Qdmv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QcUY QcC9 Qkq QY QNI QcgA.
Import GasLimit.
Import Qdmu.
Theorem YkOv {F}(start s t:state 64 F)raw pl scratch addr ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->
Ya s(strlit "p")raw ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->w2n addr+8<=w2n pl ->w2n pl<=w2n Yy ->
evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Proof.
intros M Site P Hp Sc Below Gap Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq Yasr tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB Yasr tail s t ret eq_refl E)as(a & Gate & Rest).
pose proof(Ydf _(YsA 3)Yasr eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(YP _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h & Ptr & Room & Lim & -> & Mem & G)end.
change(Yo a h)in Ptr;unfold Yo in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yaa pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yav;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaP.Ybl(strlit "p")Yasr eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcM _ _ _ _ _ _ Stores)as(u & Put & End).
pose proof(Ybc b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE b u _(loc "p")pl raw Dest Raw Put)as(_ & Cell & Other).
destruct(Ybi _ _ _ _ Put)as(L & G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YaFh u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Su).
assert(Ru:Ya u(strlit "p")raw)by(unfold Ya;rewrite L;exact Raw).
assert(Old:memory u addr=memory s addr).
{ rewrite Other by(intro Eq;subst;lia);change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun m=>m addr)(f_equal fst Data:memory a=memory s)). }
destruct(Yj7b start u end_ pl scratch(Yaa pl(n2w 136))addr ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)ltac:(lia)ltac:(unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv & W).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yet in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|exact(eq_trans W Old)].
Qed.
End Qdmv.

Module Qdmw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import QbB9.
Import QbM0 QeK.
Import QbWe QbWf QahB QEE QbIU Qab Qa2 Qah ProtectedGlobal.
Import GasLimit.
Import Qb1P QcDa QbkS QbkT QbIU Qkq QY.
Import Qdmv.
Theorem YhKa {F}(start s t:state 64 F)si pl scratch raw n addr ret:
mapped start ->reached QG.entry_call start YUI s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n addr ->w2n addr+8<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->

extra.OPT_MMAP(eval s)YadM=Some[ValWord raw;ValWord n] ->evaluate(YUI,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros M Site Si H Sc Low Old Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms)in Look;destruct(YcUr _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Yal9 pl)+32=w2n pl)by(apply YbUv;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof(YkOv start entry z raw pl scratch addr val M Visit eq_refl H Sc ltac:(lia)ltac:(lia)Hi Call)as(_ & Written).
destruct(YdBn start entry z pl(Yal9 pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp & Hz & Bound & -> & Layout).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in * end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yav;[discriminate|exact Si]).
pose proof(Ybc inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_ & W & Rest).
destruct(Ybi _ _ _ _ Put)as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)YaCX eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Yagf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Frame:memory last addr=memory u addr).
{ apply(YcpG F start u last si addr scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|left;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last addr=memory s addr);rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End Qdmw.

Module Qdmx.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae.
Import QbFB Qb8z QahB QaM QacS Qak Qci Qam7 Qgk QaME Qaf Qa8 Qab.
Local Opaque guestAst evaluate_decls.
Import QcDb.
Import QcU8 QcqI.
Import Qdmw QcgU.
Theorem YkIH input start final base scratch addr cell:
mapped start ->YeZ4 input start final base scratch addr cell ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n Yy ->
memory final addr=cell.
Proof.
intros M(s & t & len & ret & Incoming & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes)Low Old BaseHi.
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
set(np:=(base+n2w 18)%w)in *;set(pl:=Yaa si(n2w 96))in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(Y7A _ _ _ _ _ _ _ _ _ Site Run)as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(Yxb _ _ _ _ V0)as(lo & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R0 E0)as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(Yxb _ _ _ _ V1)as(vh & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(Yxb _ _ _ _ V2)as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yav;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(Yeht start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(YgP _ _ _ _ Yc1s _ _ _ _ _ R2 E2)as(after & last & Path & _ & _ & _).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & _).
destruct(YcLc b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> & Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in *.
assert(Args:extra.OPT_MMAP(eval c)YadM=Some[ValWord raw;ValWord n]).
{ cbn[YadM extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yav;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite <-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yav;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yo c pl)by(unfold Yo;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yy)with 2952790016 in BaseHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(YhKa start c t2 si pl scratch raw n addr ret M Rc Sic Hc ScC Low ltac:(lia)Sep Cap Size Args Ec)as W.
rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2),W,Keep by lia;exact Incoming.
Qed.
End Qdmx.

Module QcVN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QcgT Qf6 QaS QbvY QaWH Qan Qcs QaJE.
Import Qab Qaj Qcq6 Qcq7 QcgS Qcq8 Qcq9 Qaku QahC QkY Ql9 Qae.
Import SourceSemantics.
Import Qad Qcra QcgU QaRG QbFw QbvN QbFB QNI Qacf.
Import Qdmr Qdmx QamQ.
Theorem YfML input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->
exists d c base scratch,Yo d base /\w2n ptr+8<=w2n base /\FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr /\reached QG.entry_call start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached Yns c sys s /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory c ptr ->YPk probe ptr).
Proof.
intros D start Site Target.
destruct(Yluf input ctxt s0 k s ptr D Site Target)as(d & c & hp & scratch & Rd & Dec & Rest & H & Low & Before & (buf & Buf & Bound) & View & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YbQt start d Ygc M(Yad _ _ _ D)eq_refl Rd)as(h & Ptr & _ & Fit & _).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
pose proof(YkIH input start c hp scratch ptr(memory d ptr)M View ltac:(lia)Before Fit)as Frame.
exists d,c,hp,buf;split;[exact H|split;[exact Before|split;[exact Buf|split;[exact Bound|]]]];split;[exact Rd|split;[exact Dec|split;[exact Rest|]]];intros q probe At Word;apply(Test q probe At);exact(eq_trans Word Frame).
Qed.
End QcVN.

Module QcVO.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw.
Import Qa45 QaOY Qcqy QZ QaS.
Import Qan Qjr Qah QbY.
Local Opaque guestAst evaluate functions.
Import Qcgz QiO QbtC Qbk Qa6A.
Import Qbv0.
Theorem Yg5O {F}(s u:state 64 F)p si pl high st pad out:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qa45.attempt_validation s p u ->Yd6 p=true ->
exists v,reached QaOY.headers_after v p u /\mapped v /\YtY v high st pad out /\
Ya v(strlit "si")si /\Ya v(strlit "pl")pl /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(Yg5Z s u p si(proj1 M)Si Path Mark)as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaL en hp fp sp)by(unfold YaL;rewrite G;exact P).
pose proof(fun a L R Top=>Yd3P en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YP _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts & Tp).
split;[etransitivity;[exact(Yao _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yao _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yao _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yav;[discriminate|exact Si]|];split;[apply Yav;[discriminate|exact Pl]|].
intros a Lst Lpad High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QcVO.

Module QcVP.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ QbFK.
Import QY QPi QcJ QJ QaoU.
Import Qa6z.
Import alignment.
Import QbIZ Qae Qad QaSX.
Import QbM5.
Import Q9K QbP Qaw Qhp Qlm QaS QdK Qa2 Qdt.
Import Qa6A.
Import QbM6 QFQ Qe8 Qbi Qax.
Import Qbk Qa31 QfK.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=Yi ->Yd6 p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Import QboU.
Theorem Yg5J {F}(s u:state 64 F)si n m low high st pad out p:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
low<=w2n si ->w2n si+72<=high ->high<dimword 64 ->
reached(Ybdx(strlit "nodedb"))s p u ->Yd6 p=true ->
exists z,reached Ybpj z p u /\mapped z /\YtY z high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Bound Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in * end.
destruct(YbFf s t si 40 n low high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(YbFf b last si 56 m low high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End QcVP.

Module QcDO.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import Qa33.
Import Qih QbCj QiM.
Theorem Yk98 input ctxt s0 k d c p u addr base buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
Yo d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr ->
(forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->
exists si pl fin key b,memory b addr=memory c addr /\w2n addr+16<=w2n si /\Yho start si /\reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Yal2(memory b)pl /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base0 & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
unfold Yo in Hbase,Hp;rewrite Hbase in Hp;injection Hp as <-.
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
pose proof Hbase as Hp;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
rewrite Buf in Sc;injection Sc as <-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)as(w & Hd & _ & lim & Hlim & Fits).
unfold Yo in Hw,Hd;rewrite Hw in Hd;injection Hd as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcUG input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YbmH(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+ destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.

Qed.
End QcDO.

Module QcDP.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A.
Import Qa33 Qih Qb18.
Import Qaa QcVK QcVM QcVN Qez Qfa QaU QcVO QcVP QcDO Q9k Qf6.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example decoded_path_to_initialized_tail:Ye0 Yd6 YHq YLF Yns=true /\YeS Yd6 Yns=[Yec].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yjd7 input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->
exists u si pl(fin bs:word 64),reached QG.entry_call start Yec u /\reached Yec u sys s /\Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\
memory u si=Word pl /\w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\
YaG(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs /\(forall hdr,Yw9 start hdr ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory u ptr ->YPk probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YhfL start s ptr M(Qau.Yad _ _ _ D)Site Target)as(Sp & Ordered & HashOrder).
destruct(YfML input ctxt s0 k s ptr D Site Target)as(d & c & base & buf & Hp & Before & Buf & Below & At & Run & AfterDecode & Test).
pose proof(YP _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed & _ & Bad).
destruct decoded_path_to_initialized_tail as(Safe & Unique).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 Mc)Safe Bad AfterDecode)as(q & u & Mk & Suffix & From).
pose proof(Yc9 Yd6 Yns c u q(proj1 Mc)Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(Yk98 input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)
as(si & pl & fin & key & b & Old & PtrSi & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Yg5O v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia)ltac:(lia)B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Yg5J db u si n m(w2n ptr)_ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YcBf z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(YgLu start d c(proj1 M)At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(Yn _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End QcDP.

Module QcDQ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import Qa1N Qa6E QbCl QeY Qba QaYA.
Import Qih Qdj Qa33 QbCp.
Import QcDP Q9k.
Theorem Yi2m input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->
exists h hdr si pl key bs arr n,w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\(forall hdr,Yw9 start hdr ptr) /\(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory h ptr ->YPk probe ptr) /\reached QG.entry_call start Yyk h /\
reached Yyk h(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yal2(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yjd7 input ctxt s0 k sys ptr D Root Target)as(st & si0 & pl0 & cap0 & bs0 & Reach & From & Si0 & Pl0 & _ & Sp & PtrSi & _ & _ & _ & _ & _ & Ordered & Test).
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(YaOH input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(YbsZ input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(Yd1a st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
unfold Ya in Si0;rewrite Si in Si0;injection Si0 as <-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold Yo in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QcDQ.

Module QcDR.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qih QcqJ Qbv2 Qa33 QbaK.
Import QaVV Qfd Qaz.
Import QcDQ Q9k.
Theorem YkRw input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out(si pl bs hp:word 64),YaG(w2n hp)(globals out) /\Ycw out hp /\reached QG.entry_call start constructor_tail out /\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys /\
Ya out(strlit "si")si /\w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YPk probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yi2m input ctxt s0 k sys ptr D Root Target)
as(h & hp & si & pl & key & bs & arr & n & Sp & PtrSi & Ordered & Test & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).

destruct(YdO3 input ctxt s0 k h D Site)as(bs' & hp' & B' & H' & KeyEnd & Layout).
rewrite Bs in B';injection B' as <-;unfold Yo in H';rewrite H in H';injection H' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as -> end.
pose proof(YaT _ _(proj1 header_excludes_system)YfU(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YfU,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(At:reached QG.entry_call start YfU entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(YaH _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(YaKo input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])Sp ltac:(lia) (Ordered hp)Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(Ybx3 entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|split;[exact(Yb9t input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+ change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(YfU,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs.
+ intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End QcDR.

Module QcDS.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import QcDo Qih Qa33.
Import QcDR Q9k.
Theorem YluO input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out(si pl bs hp:word 64),Y7 out /\YaG(w2n hp)(globals out) /\Ycw out hp /\reached QG.entry_call start YnQ out /\reached YnQ out(Yh guestFn_process_unchecked_system_transaction)sys /\
Ya out(strlit "si")si /\w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YPk probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkRw input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(out & si & pl & bs & hdr & Floor & Tab & At & End & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yqq)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Yccr panLang.Skip Yqq out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Yd1g start out sys hdr lower M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)
as(v & Visit & Rest & Av & Fv & Sv & Kv & Tv).
destruct(Yd1e start v sys hdr M Visit Rest Av Fv Tv)
as(last & Reach & Tail & Al & Fl & Sl & Kl & Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-(proj2(Yam _ _(proj1 block_pointer_after_init)YnQ last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End QcDS.

Module Qdmy.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Import QbWp QahC.
Import Qcgw QiM Qdq Qats.
Import Qba.
Import Qbq5 QpX.
Definition Yiub(f:funname):=bool_decide(f=strlit "u256_ws_init") || YFF f.
Example workspace_excludes_system_target:
List.forallb(YaE Yuc Yiub)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJd {F} b(s u:state 64 F)p:code s=Yi ->Yuc p=true ->
reached(Seq Yab2 b)s p u ->exists t,evaluate(Yab2,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _ workspace_excludes_system_target Yab2 _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem YiOY {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
Yuc p=true ->reached QG.entry_call start p u ->
exists ws,Yo(YcA start)ws /\FLOOKUP(globals u)Yg3=Some(ValWord ws) /\YaG(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;assert(Early:List.forallb(YaE Yuc YFF)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YP5 Yf2 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YP5 Ymg _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YP5 YmB _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YP5 mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YP5 YBP _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
pose proof(YP _ _ _ _ Mpt Md)as Me.
change(reached(Seq Yab2 after_workspace)e p u)in T5.
destruct(YhJd _ e u p(proj1 Me)Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbnZ _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws(proj1 Me)H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YP _ _ _ _ Init Me)as Mf.
refine(Ym0 after_workspace f(w2n ws+640)(proj1 Mf)_ Yuc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yaa ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qdmy.

Module QcVQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QaS Qhp ProtectedGlobal QdK QxJ.
Import Qab Qaa QbFL Qa3O Qty Qct Qf9 QbY QaJE Qau QiB Qe7.
Import QpX Qbq5 QbSd Qcs Qan Qa2.
Import alignment.
Import Qdq Qdmy Qdj Qf6.
Theorem YgVR {F}(start s t:state 64 F)key ret:
List.In key Ytp ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
reached QG.entry_call start Yzv s ->evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,Yo(YcA start)out ->w2n out+640<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(Ya5p key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(Ya5j _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(YAX(Yaub key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Yuc(Seq(Yk2 key 24)(YaeH key))=true)by(unfold Yuc;apply existsb_exists;exists key;auto).
destruct(YiOY start u _ M B Zero Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold Yo in H;rewrite H in NH;injection NH as <-.
destruct(YaB(Yk2 key 24)_ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(Yr6 u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(YP _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaG(w2n hp+24)(globals v)).
{ exists(Yaa hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|].
intros idx' Fetch;unfold Yo in Installed,Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End QcVQ.

Module QcVR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU Qbl Qpr Qah ProtectedGlobal Qpo Qfa QpX QbNc Q9k QNI.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Import QcgT Qf6 QaS QbvY QaWH Qan Qcs QaJE.
Import Qab Qaj Qcq6 Qcq7 QcgS Qcq8 Qcq9 Qaku QahC QkY Ql9 Qae.
Import SourceSemantics.
Import Qad Qcra QcgU QaRG QbFw QbvN QbFB QNI Qacf.
Import QcVQ Qdq Qdj Qaby.
Theorem YhfK {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->
(forall out,Yo(YcA start)out ->w2n out+640<=w2n ptr).
Proof.
intros M Base Zero Site Target;destruct(YaSc start s ptr(proj1 M)Site Target)as(key & K & Global).
destruct(YeWl start s(proj1 M)Site)as(u & v & rv & post & At & Run & Visit & Frame & From & Cl).
destruct(YgVR start u v key rv K M Base Zero At Run)as(q & Q & Order).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),(f_equal(@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as <-;exact Order.
Qed.
End QcVR.

Module QcDT.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import QiM QbJd QbCq QbCo Qih.
Import Qfd Qaz.
Import QcDS QcVR Q9k.
Theorem Yltt input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out(si pl bs hp:word 64),YaG(w2n hp)(globals out) /\Ycw out hp /\reached QG.entry_call start Yo0 out /\reached Yo0 out(Yh guestFn_process_unchecked_system_transaction)sys /\
Ya out(strlit "si")si /\w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YPk probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YluO input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & (hp & fp & sp & P & O) & (floor & Heap & Low & High) & T & Visit & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & B & Test).
rewrite(proj1 P)in Heap;injection Heap as <-.
pose proof(YhfK start sys ptr M(Yad _ _ _ D) (YGk _ _ D)Root Target)as Digit.
destruct(Ya7M start s YnQ M(Yad _ _ _ D) (YGk _ _ D)eq_refl Visit)
as(ws & HpW & W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start s M(Yad _ _ _ D)Visit)as Sc.
change(reached(Seq YK1 Yo0)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YK1 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YK1,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Normal)]]. }
assert(Writes:YbHP en ws)by(exact(YaSw start en ws M At W)).
destruct(Ybke en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
destruct(YdS9 en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_ & Tout).
exists(set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+ change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(Yxo,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+ intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QcDT.

Module QcgV.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH Qaw Qah.
Import QdK QmZ Qhp.
Import QcJ QbJd Qb8K QeY.
Import Qfd Qaz.
Import QcDT Q9k.
Theorem Yhfv input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out(si pl bs hp:word 64),YaG(w2n hp)(globals out) /\Ycw out hp /\reached QG.entry_call start Yzu out /\reached Yzu out(Yh guestFn_process_unchecked_system_transaction)sys /\
Ya out(strlit "si")si /\w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YPk probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yltt input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & (floor & Ptr & Low & High) & Table & Site & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaG2 start s lower M(Yad _ _ _ D)Prior Saved Site ltac:(pose proof(YaH _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YbYw _ s sys(proj1 Ms)Next)as(t & Path & Rest).
pose proof(Yd3 _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & SlotCheck);destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-(f_equal snd Mg:globals last=globals t);exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylj "execute_block")Yo0,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(YaMq s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(Yp8 _(Ytr _)_(YaHI _) (before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqm s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QcgV.

Module QbW0.
Import QaW Qac Qbd Qc2.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QcqM QbJd QcJ QdB QaC QaX Qa33 QeC QbR QaYA Qgv QaM QY.
Import extra.
Import QcgV Q9k.
Theorem Yfc0 input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out(si pl bs hp:word 64),YaG(w2n hp)(globals out) /\Ycw out hp /\reached QG.entry_call start Yaq out /\reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys /\
w2n YF<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YPk probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhfv input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & Floor & T & Visit & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YoP YamO)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yjd entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p1 & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad & _)|(p2 & u2 & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?out _ _=>exists out,si,pl,bs,hdr end;split;[exact Floor|split;[exact T|split;[eapply reached_child;[eapply reached_child;[exact At|exact E1]|exact E2]|split;[exact R2|]]]].
split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bs|exact Test]]]]]].
- pose proof(YaT _ _(proj1 header_excludes_system)YamO _ _ sys(Ye5 _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QbW0.

Module QbF0.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QbWG QbJb QbR Qg9 QJF QcL Qai Qw7 QjC QnT Qjm.
Import QcqN Qbef QeC.
Import QO4 Qdr QaDg QAb QZ Qae Qas7 QaI.
Import alignment.
Import Qhl.


Import Qfd Qaz.
Import QbW0 Q9k.
Theorem YlsP input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists t(hdr bo hp fp sp bs:word 64),reached QG.entry_call start YrY t /\reached YrY t(Yh guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\YaL t hp fp sp /\YbK hp fp sp /\Ycw t hdr /\w2n ptr+16<=w2n bs /\w2n bs<=w2n hdr /\w2n YF<=w2n ptr /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory t ptr ->YPk probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(Yfc0 input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)
as(s & si & pl & bs & hdr & Floor & T & At & R2 & Front & PtrSi & Gap & PlHi & Below & Bs & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[exact(Yad _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq YtI(Seq YpV YrY))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YtI _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpV _ _ sys(Ye5 _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtI,_)=(None,_),B:evaluate(YpV,_)=(None,_) |- _=>destruct(Ya5c _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
destruct(Ya5g _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep)end.
eexists t,hdr,bo,_,fp,sp,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|].
split;[exact R4|split;[exact Bo|split;[exact Low|split;[exact Room|split;[exact Pa|split;[exact Oa|split;[exact Tab|split;[lia|split;[exact Below|split;[exact Front|]]]]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QbF0.

Module QJY.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU Qbz.
Section UniqueExecution.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Hypothesis closed:forallb(YaE mark outside)(functions guestAst)=true.
Context {F:Type}.
Inductive focused(p:prog 64)(s:state 64 F):prog 64->state 64 F->Prop:=
| focus_here:focused p s p s
| focus_next q t r u:mark p=false ->Yc9H mark outside p=true ->child_run p s q t ->off q=false ->focused q t r u ->focused p s r u.
Lemma YiOu p s a x q t:focused p s a x ->mark a=false ->Yc9H mark outside a=true ->child_run a x q t ->off q=false ->focused p s q t.
Proof. intro Path;induction Path;intros;[eapply focus_next;eauto;constructor|eapply focus_next;eauto]. Qed.
Lemma YUO root start p s:code start=Yi ->
(forall q u,reached root start q u ->separated mark outside q=true) ->
reached root start p s ->off p=false ->focused root start p s.
Proof.
intros C Check At;induction At as[|a x q t Before IH Edge];intros Live;[constructor|].
pose proof(YN _ _ C _ _ Before)as Cx.
assert(P:off a=false)by(destruct(off a)eqn:A;[assert(Dead:off q=true)by(exact(YDk mark outside closed _ _ _ _ Cx Edge A));congruence|reflexivity]).
pose proof(Check _ _ Before)as Safe;unfold separated in Safe;destruct(mark a)eqn:Mark.
- assert(Dead:off q=true)by(exact(YdHF mark outside closed _ _ _ _ Cx Safe Edge));congruence.
- exact(YiOu _ _ _ _ _ _(IH P)Mark Safe Edge Live).
Qed.
Lemma YaBa p s q t:focused p s q t ->mark q=true ->code s=Yi ->
forall r u,focused p s r u ->mark r=true ->q=r /\t=u.
Proof.
intro A;induction A as[p s|p s a x q t M Choice Edge Live More IH];intros End C r u B Other;inversion B;subst;try solve[congruence|auto].
match goal with E:child_run p s ?b ?y,L:off ?b=false |- _=>
destruct(Yjvc mark outside closed p s a x b y C Choice Edge E Live L)as[Eq St];subst end.
eapply IH;[exact End|exact(Ye5 _ _ _ _ C Edge)|eassumption|exact Other].
Qed.
Theorem YaeN root(start:state 64 F)p s t:
code start=Yi ->YeS(fun a=>negb(separated mark outside a))root=[] ->mark p=true ->
reached root start p s ->reached root start p t ->s=t.
Proof.
intros C Static Mark A B.
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(separated mark outside a)eqn:Q;[reflexivity|].
assert(Bad:negb(separated mark outside a)=true)by(now rewrite Q).
pose proof(Yc9(fun z=>negb(separated mark outside z))_ _ _ _ C V Bad)as In;rewrite Static in In;contradiction. }
assert(Live:off p=false)by(destruct p;cbn[off excludes_site];rewrite Mark;reflexivity).
exact(proj2(YaBa _ _ _ _(YUO _ _ _ _ C All A Live)Mark C _ _(YUO _ _ _ _ C All B Live)Mark)).
Qed.
End UniqueExecution.
End QJY.

Module Qlz.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Theorem YfZ {F}(start s t:state 64 F):code start=Yi ->
reached QG.entry_call start YaW s ->reached QG.entry_call start YaW t ->s=t.
Proof. intros C A B;destruct beacon_unique_check as[Closed Static];exact(YaeN _ _ Closed QG.entry_call start YaW s t C Static eq_refl A B). Qed.
End Qlz.

Module QaeJ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qfd Qaz.
Import QbF0 Q9k.
Theorem Y9o input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b,reached QG.entry_call start YaW b /\reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory b ptr ->YPk probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(YlsP input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)
as(s & hdr & bo & hp & fp & sp & bs & At & From & Bo & Low & Room & P & O & Tab & Before & Below & Front & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YL0 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(Yb6L _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)Prior Saved Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>destruct(YaZp _ _ _ Mb A(proj1(proj2(proj2 Kept)))H)as(Builder & lo & Limit & Pt & Bt & Kt)end.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of End with reached _ ?t _ _=>exists t end;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|split;[exact End|]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kt,Keep;try reflexivity;lia.
Qed.
End QaeJ.

Module Q7E.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qfd Qaz.
Import QbF0 Q9k.
Import Qlz QaeJ Qdh Qdm Qac.
Theorem Ydvz input ctxt s0 k first lower ptr b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->Ya first(strlit "target")ptr ->lower<=clock first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory first ptr ->YPk probe ptr.
Proof.
intros D start At Hit Frame Target Cut Prior Saved.
destruct(Y9o input ctxt s0 k first lower ptr D(Yn _ _ _ _ _ _ At Hit)Target Cut Prior Saved)
as(other & Other & Rest & Word).
assert(other=b)by(exact(YfZ start other b(evaluate_decls_functions _ guestAst s0 D)Other At));subst other.
intros q probe Reach Eq;apply(Word q probe Reach);rewrite Eq;exact(f_equal(fun st:state 64 _=>memory st ptr)Frame).
Qed.
End Q7E.

Module QcDU.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp Q16.

Import QjX QcF Qan.
Theorem YhfG {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdR 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n target ->w2n target+8<=w2n owner ->memory done_ target=memory sys target.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtK start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(Ydvy start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(YetP start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(YdEl second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yaj(Yl second)base 8 src);rewrite Frame;exact Slot|change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 target Above Below);change(memory(Yl second)target=memory sys target);rewrite Frame;change(memory after target=memory sys target).
rewrite(K1 target Above Below);change(memory(Yl mark)target=memory sys target);rewrite E;exact(K0 target Above Below).
Qed.
End QcDU.

Module QcDV.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import QcDU.
Theorem YkRA input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
exists st last rv target tx log builder,Ya sys(strlit "target")target /\memory st target=memory sys target /\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
Ya st(strlit "addr")target /\w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\YaV st bs pl rows n bo arr tx log builder /\exists result,Yl result=Yl last /\YayU sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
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
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st target=memory sys target)by(exact(YhfG start sys mid mark after second st target lower tx h M(Yad _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End QcDV.

Module Qbb0.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import Qaby QhV QpR Qa8.
Theorem Yd8l input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV st bs pl rows n bo arr tx log builder ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(Yl last)target=memory st target);now rewrite Eq.
- assert(MarkG:YaV en bs pl rows n bo arr tx log builder)by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Ya6e en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:YaV before bs pl rows n bo arr tx log builder)by(change(YaV(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaN _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y4T start sys target M(Yad _ _ _ D)Sys Target)as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite <-(YlG _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)),
(proj2(Yam _ _(proj1 nibble_key_checked)YBU post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(Yn _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YjH before done_ target rv(YN _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yl last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yl before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yl en)target=memory st target);now rewrite Entry|left;unfold Ybp;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qbb0.

Module QC0.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Theorem Ydgv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
Ybp bs pl rows n log bo arr builder tx base bytes ->YA base bytes a ->
(w2n a+8<=w2n buf \/ w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
destruct(YaCl u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm & Keep).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a(or_introl Region)Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.

Theorem YbBP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run Low High.
eapply(Ydgv s t bs pl rows n bo arr tx log builder ret a M G Buf Lo Floor Run(n2w 88)(w2n bs+80-88)).
- unfold Ybp;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n a+8<=w2n buf);lia.
Qed.
End QC0.

Module Qbq6.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import QcDV Qbb0 QC0 Qb4.
Theorem YkRt input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target /\memory codefin target=memory sys target /\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup /\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target /\
w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\YaV lookup bs pl rows n bo arr tx log builder /\YbTu sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder.
destruct(YkRA input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(YcGI input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:YaV result bs pl rows n bo arr tx log builder)
by(change(YaV(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YWr start lookup next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:YaV lookup bs pl rows n bo arr tx log builder).
{ apply(Yab5 result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(YmH input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YbBP lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yl result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(Yd8l input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qbq6.

Module QaWI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Definition system_fields:=match Yah6 with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YKZ system_fields.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Theorem Ybad {F}(start last:state 64 F)msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yj last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(Yd3 _ _ _ _ _ Steps)as Reach.
pose proof(YaH _ _ _ _ Reach)as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yre _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;
destruct(YbcR st _ _(proj1 Map)Arena B)as(m & -> & Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(Ygcs ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End QaWI.

Module Qanb.
Import QaA QCt Qbo.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import Qa6.
Import Qbq6 QalC QaWI Qdm Qir.
Theorem YkRF input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists wrapper last msg tx log builder target,Ya sys(strlit "target")target /\memory wrapper target=memory sys target /\Yj wrapper msg 24=Word target /\reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last /\clock fin=clock last /\
Ya wrapper(strlit "m")msg /\(Yah bs tx /\w2n YF<=w2n bs) /\YaV wrapper bs pl rows n bo arr tx log builder /\exists fence first,YcR wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YkRt input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(YmH input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Ydgw lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:YaV ready bs pl rows n bo arr tx log builder)by(change(YaV(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(YafW YFr YkT Yg0 ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaN _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Yada input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(YasZ _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par & Self & Path).
pose proof(YaED sys par(proj1 Ms)Self)as <-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(Ybad start wrapper msg target lower M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yl ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y3n ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YaHT ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qanb.

Module QapW.
Import QCy.
Import QaA Qbo.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qa6.
Import Qanb QCy.
Import QvR Qvm.
Theorem YkRB input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists en mid frame msg te before returned out tx log builder target,Yj en msg 40=Word(n2w 30000000) /\Ya sys(strlit "target")target /\memory en target=memory sys target /\Yj en msg 104=Word target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en /\
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg /\Yg4 en msg te /\
(Yah bs tx /\w2n YF<=w2n bs) /\YaV en bs pl rows n bo arr tx log builder /\(exists fence first,YcR en bs pl rows n bo arr tx log builder msg fence first) /\YfK en msg bs /\
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX before /\
Ya before(strlit "out")out /\Yl before=Yl returned /\
exists entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry /\
reached Ybe entry Ycl en /\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YkRF input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper & last & msg & tx & log & builder & target & Target & OperandEq & To & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm).
pose proof(YaH _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yj wrapper msg 40=Word(n2w 30000000)).
{ refine(proj2(YcWH start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YQQ start lower M(Yad _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YJC start wrapper msg lower M(Yad _ _ _ D)Root U P ltac:(lia)Msg)as(ptr & Low & Region & Cell).
destruct(Y6O input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:Yg4 wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(Yage input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
destruct Inputs as(actual & Lower & UpperT & Cell24 & Cell32 & Cell104 & Cell136 & ZeroTail).
rewrite To in Cell24;injection Cell24 as <-.
assert(Inputs:YfK wrapper msg bs)by(exists target;auto 8).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:YaV entry bs pl rows n bo arr tx log builder)by exact G.
destruct(YcGS entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(WarmE:YcR en bs pl rows n bo arr tx log builder msg fence first)by(exact(YBJ entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfK en msg bs)by(exact(YYP entry en msg bs h stop Inputs Prefix(YNe entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Room:w2n msg+176<=w2n h)by(exact(YNe entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap & o & f & Heap & _ & _ & BFit & TFit & _);unfold Yo in H0,Heap;rewrite H0 in Heap;injection Heap as <-.
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:Yj en msg 104=Word target).
{ unfold Yj;rewrite Keep;[exact Cell104|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]|];split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(Yn _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End QapW.

Module QcgW.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbK QfD QAf Q2J Qvm Qai QbG Qaw Qjm QA5 QdE Qft QZK QiX QbF QY QbB QcQ QDD QU QZ QaQ QbD QmU QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap QgB.
Import Qaz0 QaE Qac QaK5 Qam Qc2 QhG.
Import QQ8 Qa2 Qag.
Theorem Yga0 input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Proof.
intros D start Site.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yasz start s C Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(YeD input ctxt s0 k QG.entry_call YfI op(strlit "cur_cont")D Open ltac:(cbn;auto))as(prev & Cur).
destruct(YeD input ctxt s0 k QG.entry_call YfI op(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
destruct(Y09 op z parent prev(n2w 0)msg ret(YN _ _ C _ _ Open)Ev Cur K Arg Run)as(child & rec & Ret & Active & Current & A & B & Kind & Payload).
exists rec;change(FLOOKUP(globals(Yl s))(strlit "cur_cont")=Some(ValWord rec) /\Yj(Yl s)rec 16=panSem.Word(n2w 0));rewrite End;exact(conj Current Kind).
Qed.
End QcgW.

Module QafM.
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
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qmo QgB QXi Qa2.
Import QbRw QcW.
Import QcqX QbQ QXC ProtectedGlobal QbA Qaw.
Import Parameters.
Theorem YcRb {F}(s t:state 64 F)parent kind msg ret:
mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->YpE s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YG child /\Yj t child 32=panSem.Word(n2w 0) /\Yab t child.
Proof.
intros Map(h & fp & sp & (Hp & Fp & Sp) & _ & _ & Floor & Order & Roof & _)Ev Cont K Msg E.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YiPY entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child & -> & Fr & Gap & B & L & Cap & Placed).
destruct(YeuH entry u msg(ValWord child)Map eq_refl New)as(ch & Eq & Arena & _);injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply(YcRe v z child parent kind msg ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(Position & Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(YbD _ _(Ybw _ 4)YaBd _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite Yq by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(Yab z child);unfold Yab,Y8 in *.
destruct Placed as(f & Low & Floor' & Len & Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem YbZs {F}(s t:state 64 F)parent kind msg ret:
mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->YpE s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YG child /\Yab t child.
Proof.
intros M A E C K Msg Run;destruct(YcRb s t parent kind msg ret M A E C K Msg Run)as(child & R & Ev & Fr & _ & Buf).
exists child;auto.
Qed.
End QafM.

Module QcgX.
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
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qmo QgB QXi Qa2.
Import QbRw QcW.
Import QcqX QbQ QXC ProtectedGlobal QbA Qaw.
Import Parameters.
Import QafM Qbc5.
Definition YeuF {F}(s:state 64 F)child:=
exists cur gas,Yj s child 32=panSem.Word cur /\Yj s child 64=panSem.Word gas /\
w2n cur mod 32=0 /\ YSc(w2n cur/32)+w2n gas<=200000000.
End QcgX.

Module Qb80.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbK QfD QAf Q2J Qvm Qai QbG Qaw Qjm QA5 QdE Qft QZK QiX QbF QY QbB QcQ QDD QU QZ QaQ QbD QmU QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap QgB.
Import Qaz0 QaE Qac QaK5 Qam Qc2 QhG.
Import QiP QcK QbA.
Import QQ8 QcgW QcgX QafM QZK QkO Qlg Qbh QiV Qbc5.
Theorem YeAR input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->YD s child ->
exists msg rec gas,memory s(msg+n2w 40)%w=panSem.Word gas /\Yj s child 112=panSem.Word msg /\Ypc s child rec /\
Yj s child 32=panSem.Word(n2w 0) /\Yj s child 64=panSem.Word gas /\Yj s child 192=panSem.Word(n2w 0) /\
(w2n gas<=200000000 <->YeuF s child) /\
exists n,Yys 1 s=Some n /\ w2n gas+1<=n<=w2n gas+2.
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(Yasz start s C At)as(en & z & msg & ret & Open & Msg & Kind & Arg & Run & End & Clock).
destruct(Ybiz start s lower M B U P At Time)as(m & Arg' & Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as <-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YX9 en z _ Run)as Tick.
destruct(Y3X start en(lower+1)M B U P Open ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI en(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybo en msg 120)as L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YFz en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YRU en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Len G Bank Run)as(f & _ & Ret & Ef & _ & Field & Gas & _).
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YTy en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_ & Keep & _).
unfold YD in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as Align;subst f.
destruct(YcRc en z parent(n2w 0)msg fp sp len g bank ret Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(ch & Rc & _ & _ & _ & Spill).
rewrite Ret in Rc;injection Rc as <-.
assert(Arena:Y7 en)by(exists hp,fp,sp;repeat split;assumption).
destruct(YcRb en z parent(n2w 0)msg ret Me Arena Ev Cur Kind Msg Run)as(ch & Rc & _ & _ & Zero & _);rewrite Ret in Rc;injection Rc as <-.
pose proof(f_equal(@memory _ _)End)as Mem;change(memory s=memory z)in Mem.
assert(Cells:Yj s child 32=panSem.Word(n2w 0) /\Yj s child 64=panSem.Word g /\Yj s child 192=panSem.Word(n2w 0)).
{ unfold Yj in *;rewrite Mem;auto. }
destruct(Yga0 input ctxt s0 k s D At)as(rec & Cr & Tag).
assert(HG:globals s=globals z)by exact(f_equal(@globals _ _)End).
assert(E:YD s child)by(unfold YD;now rewrite HG).
exists msg,rec,g;split;[rewrite Mem,Keep;[exact G|rewrite Yq by lia;lia]|split;[unfold Yj in *;now rewrite Mem|split;[exact(conj E(conj Cr Tag))|]]].
destruct Cells as(Z & R & S);split;[exact Z|split;[exact R|split;[exact S|split]]].
- split;[intro Cap;exists(n2w 0),g;exact(conj Z(conj R(conj eq_refl Cap)))|].
intros(cur & fuel & Hz & Hg & _ & Cap);rewrite Z in Hz;rewrite R in Hg;injection Hz as <-;injection Hg as <-;exact Cap.
- assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
exists(Ygp s[(child,rec)]);split.
+ unfold Yys,YaS2;unfold YD in E;rewrite E,Cr;cbn[ValWord];rewrite(Yc3W _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];now rewrite YcYd.
+ change(w2n g+1<=Ybh s child 64+Ybh s child 192+1+YgO s child rec+0<=w2n g+2).
unfold Ybh;rewrite R,S;change(w2n(n2w 0:word 64))with 0;unfold YgO;destruct(_ && _)%bool;lia.
Qed.
End Qb80.

Module QU5.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Definition Ycwc(p:prog 64):=match p with If _(DecCall _ _ f[]_)_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition YFD:=map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition YZV:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YFD).
Definition YgFC p:=negb(separated Ycwc YZV p).
Lemma YfgC {F} mark p(sys s t:state 64 F):
forallb(YaE mark YZV)(functions guestAst)=true ->
forallb(YaE(fun q=>negb(separated mark YZV q))(outside_names YFD))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark YZV q))(outside_names YFD)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark YZV q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark YZV q)) (outside_names YFD)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark YZV p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YaBa mark YZV Closed root sys p s
(YUO mark YZV Closed root sys p s C Safe A Live)Hit C p t
(YUO mark YZV Closed root sys p t C Safe B Live)Hit)).
Qed.
Example preparation_unique_tables:
forallb(YaE Ycwc YZV)(functions guestAst)=true /\
forallb(YaE YgFC(outside_names YFD))(functions guestAst)=true /\
excludes_site YgFC(outside_names YFD)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YLP {F}(sys s t:state 64 F):
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A & B & C);exact(YfgC Ycwc preparation sys s t A B C eq_refl). Qed.
Import QhG.
Example prepared_unique_tables:
forallb(YaE Yabf YZV)(functions guestAst)=true /\
forallb(YaE(fun q=>negb(separated Yabf YZV q))(outside_names YFD))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated Yabf YZV q))(outside_names YFD)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem Yaif {F}(sys s t:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A & B & C);exact(YfgC Yabf prepared sys s t A B C eq_refl). Qed.
End QU5.

Module QaYF.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH QaE Qiy QiN QaA1 Qbq.
Import QaFe.

Import asm.
Import QKy QbN QaB.
Import panLang.
Import QU9 QAg QYN Qir.
Import Qarl QaHn Qad QcP Qae Qa2 Qab QMu Q7R Qap.
Import Qast QacV Qajz Qj6 Qai QQ Qat Qag6 QiN QaW.

Import QaEW QfU QRT Qy7 QaF QaFe.
Import QaJ9 QawZ QaMg.
Import Qa2S.
Definition YVk j:=j<=272 /\ ~List.In j[48;56;80].
Lemma YiwT child msg j:YdJ child ->YG child ->w2n msg+176<=scratchStart ->YVk j ->
(forall i,List.In i[104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\
(forall i,List.In i[48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size(Fit & Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !Yq in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in *;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma YfQ7 {F}(en:state 64 F)child msg j:
mapped en ->YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YVk j ->
forall initial p,YZj p=true ->forall s r t,reached YaF en p s ->Yl7(child+n2w j)%w initial s ->
evaluate(p,s)=(r,t) ->Yl7(child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure s t r(YN _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(YiwT child msg j Cells Fr Size Slot)as(Msg & Frame).
unfold Yl7 in *;rewrite(Yepf en s t child msg(child+n2w j)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma YaNR {F}(en s t:state 64 F)child msg rv j:
mapped en ->YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YVk j ->
Yf0 en(child+n2w j)%w ->reached YaF en Yfn s ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->Yj t child j=Yj s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:YdX YaF en(Yl7(child+n2w j)%w(Yj s child j))Yfn).
{ refine(YxF _ _ _(Yws _ _)YZj _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(YfQ7 en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbbK en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma YaNs {F}(en s t:state 64 F)child msg j:
mapped en ->YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YVk j ->
reached YaF en YnU s ->evaluate(YnU,s)=(None,t) ->Yj t child j=Yj s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:YdX YaF en(Yl7(child+n2w j)%w(Yj s child j))YnU).
{ refine(YxF _ _ _(Yws _ _)YZj _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(YfQ7 en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QaYF.

Module Qa9n.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
Import QaYF.
Theorem Yipf input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
List.In j[8;16;232] ->Yf0 en(child+n2w j)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136 /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YVk j /\ j<>64 /\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold YVk;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YaNR en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YamS copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YaNs en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykd en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YGr owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YQu en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qa9n.

Module Qahn.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qa9n.
Theorem YfcI input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
List.In j[8;16;232] ->Yf0 en(child+n2w j)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yipf input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_ & Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qahn.

Module Qah8.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QdX QhH QzF QaE.
Import Qcf QhL Qcl Qci Qbu QaQ QaM QaB.
Import QVl QU4 Qdd QdH ProtectedGlobal QhJ Qah QqC Qay QaH Qj5.
Lemma YdH8 {F}(en z:state 64 F)v cap:
code en=Yi ->YdS cap(globals en) ->evaluate(YaX,en)=(Some(panSem.Return v),z) ->YdS cap(globals z).
Proof.
intros C Order Run.
assert(Marks:YbnW en cap 0)by(intros st sh tail R _;exact(YaGC en st cap _ C Order R eq_refl)).
exact(YcN9 en cap 0 C Marks(YaX,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(YEu(strlit "frame_mem_ptr")))YaX=true.
Proof. vm_compute;reflexivity. Qed.
End Qah8.

Module Qble.
Import Qas.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QC0 Qbb0 Qage Qbn.
Theorem YivT input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaR ex bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:YaR mark bs tx msg fence first owns)by(change(YaR(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Y8q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YGr owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold Ybp;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaR result bs tx msg fence first owns /\memory result target=memory after target).
{ destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|change(memory(Yl result)target=memory after target);now rewrite Hit].
change(YaR(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaR m bs tx msg fence first owns)by(change(YaR(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Y8q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3 & Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact A).
destruct(Yeo3 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End & Wb).
split;[change(YaR(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yl result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(Yn _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(Yd8l input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(YnF z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read Time Target),(Wz target Obs).
change(memory(Yl m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:YaR lookup bs tx msg fence first owns).
{ apply(YGD result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yl ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YbBP lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (YnF lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2 & _o & _f & _w & H2 & _ & _ & Bf & Tf & Mf & Mt & End & _);unfold Yo in H,H2;rewrite H in H2;injection H2 as <-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yl mark)target=memory ex target);now rewrite Entry.
Qed.
End Qble.

Module QaeK.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qble.
Theorem Yd0V input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
Yf0 en(child+n2w 112)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Ya sys(strlit "target")operand ->Yj en msg 104=panSem.Word operand ->
Yj ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _ & Field104 & _);rewrite Field104 in Op;injection Op as <-;rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
pose proof(YivT input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YfNr input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/memory(Yl ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+ change(memory(Yl gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yl ex)ptr=memory en ptr);now rewrite Frame,Eq.
+ pose proof G as(hp0 & o & f & w & _ & _ & Hi & Bf0 & Tf0 & Mf0 & Top0 & Hf & _);change(w2n Yy)with scratchStart in Hi;lia.
+ intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
+ intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaeK.

Module Qapb.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import Qadv.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaeK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.
End Qapb.

Module QbJk.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QU9 QaO Qco QpO QkX QaB Qhz QcZ.
Definition warm_mark_args:list(exp 64):=[Yf3 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcP Qgr QaA Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j Qap.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yaah fee,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(YcW s t None _ _ Charge)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(YI8(set_locals l(dec_clock s))done_ child rv Ev Call)as(G & Word).
split;[exact Names|split;[change(globals(Yl t)=globals s);now rewrite Fr|intros a A B;change(memory(Yl t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Import Qcd QgW Qamm QeE Qbf QbA.
Lemma YdKQ {F}(s t:state 64 F)child fee floor a b tab:
mapped s ->YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->YeH s floor child a b ->
evaluate(Yaah fee,s)=(None,t) ->
YeH t floor child a b /\locals t=locals s /\globals t=globals s /\Yaj t child 168 tab.
Proof.
intros M Fr Ev(D & Cell) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)E.
destruct(returning_delegation_fee s t child fee M Ev E)as(Names & Gl & W).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Keep:forall i,i=168 \/ i=176 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
assert(Row:forall r,YaM s floor r ->YaM t floor r).
{ intros r R;apply(Yed s t floor r R Dom Byte).
pose proof(YaSm s floor r R)as((Base & Width & Wide & Rep) & _).
intros base len addr Seg(Lo & Hi);pose proof(Ycu s Yy _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & End).
pose proof(proj1 Fr)as Bound;change(w2n Yy<=w2n child)in Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia. }
split;[|split;[exact Names|split;[exact Gl|split;[now rewrite Dom|unfold Yj;rewrite Keep by auto;exact Cell]]]].
unfold YeH,Y8 in *;rewrite !Keep by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Row a Ra)(conj(Row b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbJk.

Module QbmZ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QU9 QaO Qco QpO QkX QaB Qhz QcZ.
Definition warm_mark_args:list(exp 64):=[Yf3 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcP Qgr QaA Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import QaTG Qabx QU9.
Import QbJk QgW QsA Qcd Qjc Qap QbA.
End QbmZ.

Module QVu.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QgW Qap QZ QbA Qcd QeE Qbf Qa4.
Open Scope N_scope.
Lemma YcLj {F}(s t:state 64 F)hp child a b:
YeH s hp child a b ->YG child ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->YeH t hp child a b.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)(Low & End & _)Dom Byte Old High.
assert(P:forall r,YaM s hp r ->YaM t hp r).
{ intros r R;apply(Yed s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg(Lo & Hi).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound);apply Old;lia. }
assert(C:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply High;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeH;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra)(conj(P b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QVu.

Module Qbo0.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import QaIH QbJf Qbk9 Qm7 QtS QbyR QbC QcP.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:
code s=Yi ->@Y7o F f ->reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yl t=Yl last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(YbGl _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & Site & End & Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YA4 _ _ _ _ _ _ _ _ _ R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & _ & Site & End & ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Import QU9 Qcd QgW QeE Qbf QbmZ Qap QbA.
Import Qawj QVu Qcj QbJk QsA.
Lemma YfGU {F}(s t:state 64 F)floor hp stop child a b:
YeH s floor child a b ->w2n floor<=w2n hp ->YG child ->w2n hp+20<=w2n Yy ->
YbdL s t hp stop ->memaddrs t=memaddrs s ->be t=be s ->YeH t floor child a b.
Proof.
intros Rows Older Fr Room(_ & _ & W)Dom Byte.
apply(YcLj s t floor child a b Rows Fr Dom Byte).
- intros addr Low;apply W;left;lia.
- intros addr High;apply W;right;change(w2n hp+20<=scratchStart)in Room;lia.
Qed.
Lemma YfGT {F}(s t:state 64 F)msg child hp stop:
Ybf s child msg ->YG child ->w2n msg+176<=w2n hp ->w2n hp+20<=w2n Yy ->
YbdL s t hp stop ->Ybf t child msg.
Proof.
intros(A & B)(Low & End & _)Msg Room(_ & _ & W);change(w2n child+280<=2965299200)in End;change(w2n hp+20<=scratchStart)in Room.
assert(C:forall i,i<=176 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i I;unfold Y8;f_equal;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply W;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybf;rewrite !C,!M by lia;exact(conj A B).
Qed.
End Qbo0.

Module Qbo1.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH QaE Qiy QiN QaA1 Qbq.
Import QaFe.

Import asm.
Import QKy QbN QaB.
Import panLang.
Import QU9 QAg QYN Qir.
Import Qarl QaHn Qad QcP Qae Qa2 Qab QMu Q7R Qap.
Import Qast QacV Qajz Qj6 Qai QQ Qat Qag6 QiN QaW.
Import QawZ.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yfn s ->lower<=clock(snd(evaluate(Yfn,s))) ->
w2n addr<scratchStart ->forall initial site args,YJ site(strlit "compute_jumpdests")args ->
YcC Yfn s(Yl7 addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaN _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(YcUc start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(Yaqc u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(Y2X(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold Yl7 in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Yfn)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qtv QaYF QaG QgW Qcj.
Theorem YfYy {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=Word msg ->reached YaF en Yfn s ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->Ybf s child msg ->
(forall f,f=168 \/f=176 ->Yf0 en(child+n2w f)%w) ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Rt R L Order.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof G as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(YbFP s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:YdX Yfn s(Yl7 addr(memory s addr))Yfn).
{ refine(YxF _ _ _(Yws addr(memory s addr))YZj _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold YZj in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure u z o(YN _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+ destruct p;try discriminate Direct;unfold Yl7 in *;rewrite(YbFI en u z child msg addr _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower addr M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
- intros j J;apply(YaNR en s t child msg rv j Me Ev Cells Fr Link);try assumption.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ split;[lia|cbn;lia].
+ exact(Order j J).
Qed.
End Qbo1.

Module Qbo2.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH QaE Qiy QiN QaA1 Qbq.
Import QaFe.

Import asm.
Import QKy QbN QaB.
Import panLang.
Import QU9 QAg QYN Qir.
Import Qarl QaHn Qad QcP Qae Qa2 Qab QMu Q7R Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
YdX YaF en(Yl7 addr initial)YnU.
Proof.
intros M Ev Cells V Away Below.
refine(YxF _ _ _(Yws addr initial)YZj _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold YZj in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure s z o(YN _ _(proj1 M)_ _ Visit)E)Val).
+ destruct p;try discriminate Direct;unfold Yl7 in *;rewrite(YbFI en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)YnU)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qtv QaYF QaG QgW Qcj.
Theorem YfNl {F}(en s t:state 64 F)child bs tx msg fence first owns pl rows n bo arr log builder floor a b:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=Word msg ->reached YaF en YnU s ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->
evaluate(YnU,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->Ybf s child msg ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros M Ev Cells Fr Link At Reg G Run Rt R L.
pose proof G as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(YbFP s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg addr(memory s addr)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
- intros j J;apply(YaNs en s t child msg j M Ev Cells Fr Link);try assumption.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ split;[lia|cbn;lia].
Qed.
End Qbo2.

Module Qbo3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QaO Qco QpO QkX QaB Qhz QcZ.
Import QaA3 QbR6 QEH.
Import QcP Qgr QaA Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import QaTG Qabx QU9.
Import QbJk QgW QsA Qcd Qjc Qap QbA.
Theorem YiLX {F}(copied last:state 64 F)child tab key bs tx msg fence first owns floor hp account storage:
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 tab ->Yj copied msg 152=Word tab ->YaR copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
YeH copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yo copied hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\(exists stop target,w2n floor<=w2n stop /\YeH warmed stop child target storage) /\forall a,YGr owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root Yj8 copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(YaEU c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YCU,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yaj mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yo mid hp)by(unfold Yo;rewrite Gl;exact H).
assert(Rm:YeH mid floor child account storage).
{ destruct Rows as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
unfold YeH;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yhs copied mid floor account Mem Dom Byte Ra)(conj(Yhs copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:YaR mid bs tx msg fence first owns).
{ refine(YGD copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(YaXN mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
destruct(YdKQ mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw & _).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya3 _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(YaXN mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(YcFk paid warmed child tab key bs tx msg fence first owns(YP _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
destruct(YdKQ mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp & _).
assert(Hp:Yo paid hp)by(unfold Yo;rewrite GpGl;exact Hm).
destruct(YfNc paid warmed child tab key floor hp account storage(YP _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_ & stop & target & Span & Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qbo3.

Module Qbo4.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QgW Qap QbA.
Import Qcj.
Lemma YfBK {F}(s t:state 64 F)bs tx msg fence first owns child:
YaR s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YG child ->
(forall a,YGr owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a) ->
Ybf s child msg ->
Ybf t child msg /\ Y8(memory t)child 168=Y8(memory s)child 168.
Proof.
intros G Region Fr Keep(Ac & St).
pose proof G as(hp & old & fresh & warm & _ & _ & Lim & _ & _ & _ & MsgEnd & First & _).
destruct Fr as(Scratch & End & _);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off=168 \/off=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off O;unfold Y8;f_equal;apply Keep.
- right;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Keep.
- assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)).
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);lia.
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);lia. }
unfold Ybf;rewrite !C,!M by lia;auto.
Qed.
End Qbo4.

Module QYO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Theorem YeFM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let owns:=YR bs pl rows n bo arr tx log builder fence first in
R s ->List.In row tx_rows ->Yaj s tx(record_offset row)(Yv item) ->
Yo s hp ->YaM s hp item ->
YIV(Yv item)(array_order(table_arrays_at item))(YcT(table_arrays_at item))key hp(Yas item) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\Yv target=Yv item /\Yas target=Yas item /\YaM t stop target) /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
destruct(YbO5 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YhL s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)
as(stop & target & Hp & Span & Addr & Size & Done & Tables' & Keep).
split;[eapply Ycd;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YhL fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End QYO.

Module Q39.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qaq Qbm Qcq QaG QaA Qbf Qf8 Qaz Qbc QjW.
Lemma Yatw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready & Away).
assert(Key:YR bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YS in Away;apply W;lia.
Qed.
End Q39.
