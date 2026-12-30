From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0094 ProofBatch0102 ProofBatch0103 ProofBatch0127 ProofBatch0130 ProofBatch0145 ProofBatch0171.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.
From Candidate Require Import ProofBatch0172Heap.
From Candidate Require Import ProofBatch0172EndRate ProofBatch0172Rate10.
From Candidate Require Import ProofBatch0172TightEnd.
Module EndWD_small.
Import Base Classical words alignment lemmas finite_map alist extra list string mlstring asm panLang panSem panProps Ast SourceSemantics Parameters QT QU QQ QN Qay Qaj Qaa.
Import QJ QG Qae Qat QaC Qax Qao Qa3 QdP QNm QcB QdC Qgl Qgi QhM Qdx Qdt QdG Qa5 QaZ Qai Qaf QaH Qau.
Import Qdz QdW8 Qtr Ql7 QaD3 Qb0 QO1 Qbju Qblb Qblc Qb2 QPU QaL Qad QZ Qfr Qa2U QaNP Qam QcG Qct Qd8 QPi Qd9.
Import Qa8 Qbc6 Qbjv QY QcJ QdB Qbq1 Qbq2 Qbq3 QaM Qa2V Qbq4 Qgu Qabq Qdf QdW3 QdgK QaP Qd3 QmQ QcCQ Qab Qb8Z QbB.
Import QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import EndWD.
Local Opaque CountedTrie.ridge_work.
Definition price:=Eval vm_compute in CountedTrie.ridge_work 710000 Qb7E.set_price EndDigest.price.
Theorem covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
 QbVS.Ycbd start ->Ycj QG.entry_call start call(YI call+price)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YaIa(YaI _ _ Yjvn(YaI _ _ Qb7E.sharp_set EndDigest.covered)))))).
intros input ctxt s0 k(D & Facts & (_ & _ & _ & _ & _ & Arrays & Withdrawals & _) & Live & SetFee & RootFee) base SmallBS caller r result cost R Mc.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold base in *;set(start:=set_clock k s0)in *.
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
destruct(EndIndexed.block_origin _ _ wd ltac:(intros[Bad|[Bad|[]]];discriminate)(proj1 M)R)as(block & At & Path).
assert(Here:YJ call(strlit "build_mpt_indexed")wd)by(split;reflexivity).
assert(Which:Some wd=List.nth_error YZl 2)by reflexivity.
pose proof(Arrays Sites)as Values0;pose proof(Withdrawals Sites)as Prefix.
destruct(YfVv input ctxt s0 k block call caller D Sites At(Yac _ _ _ _ Path))
as(rows & arr & n & hdr & mark & Hit & Ptr & Count & Bound & Front & Room & Cap & Order & Key & Alloc & Values & en & si & pl & _ & _ & _ & _ & Cnt & Si & Obj & Fits).
pose proof(YeeS block caller call wd si pl Si Obj Path Here)as Pl.

set(frame:=Yaaf pl arr mark n).
assert(Geometry:forall a,cells(Y5m arr mark n)a ->w2n arr<=w2n a /\w2n a+8<=w2n mark).
{ intros a(j & J & [->| ->]);unfold YpN;rewrite Yq by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YiFA start block caller call wd mark frame M(Yad _ _ _ D)Sites At Path Here Alloc Below Held)
as(mid & bo & Reach & Tail & Bo & Before & Fl & F).
destruct(YiFq start mid caller call wd bo frame M(Yad _ _ _ D)Sites(Yn _ _ _ _ _ _ At Reach)Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t & Next & To & Bt & Ft & V).
(* At the first system call the live payload has one 44-byte record
   per withdrawal. V preserves the original payload count at that site. *)
assert(Small:n<=710000).
{ pose proof(Yn _ _ _ _ _ _ At (Yn _ _ _ _ _ _ Reach Next))as Beacon.
destruct(Qaud.YcoW t (strlit "build_mpt_indexed") call caller wd
 ltac:(vm_cast_no_check(eq_refl true)) To Here)as(z & v & h & t0 & Run & _).
rewrite(proj2 Qdm.beacon_call_shape)in Run.
destruct(Qagm.YX8 t z Qdm.Yk9 (YN _ _(proj1 M)_ _ Beacon) Run)as(ls & rv & fin & Done & Eq & Inside & _).
assert(Sys:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock t))).
{ eapply Yn;[|exact Inside]. rewrite(proj1 Qdm.beacon_call_shape),(proj2 Qdm.beacon_call_shape)in Beacon.
eapply reached_child;[exact Beacon|apply seq_left_run]. }
destruct(Qhi.YeAw input ctxt s0 k _ 0 D Sys (N.le_0_l _) U P)
 as(b & hdr0 & bo0 & a0 & p0 & data & count & bs & Visit & _ & _ & _ & _ & Inputs & _).
pose proof(Qlz.YfZ start b t(proj1 M)Visit Beacon)as ->.
destruct Inputs as(Pt & Bs & _ & _ & Low & Span & _ & Nw).
assert(Pc:Ya caller(strlit "pl")p0).
{ unfold Ya;rewrite (QdP.YiQ (strlit "pl") YaW t call caller ltac:(vm_cast_no_check(eq_refl true)) To);exact Pt. }
unfold Ya in Pc;rewrite Pl in Pc;injection Pc as <-.
destruct V as(_ & Cw & _).
change(memory t(pl+n2w 56)%w=Word(n2w n))in Cw.
unfold Yj in Nw;rewrite Cw in Nw;injection Nw as <-.
pose proof(SmallBS t bs Beacon Bs).
change(2701131776<=w2n data)in Low.
change(n<=4294967296)in Bound.
rewrite w2n_n2w in Span.
rewrite N.mod_small in Span by(change(n<18446744073709551616);lia).
lia. }
assert(Preserved:holds frame(memory caller)).
{ pose proof(Yn _ _ _ _ _ _ Reach Next)as ReachT.
destruct(YBI(YuD(strlit "txroot"))(strlit "build_mpt_indexed")YaW tx_root_allocation t caller call wd eq_refl To Here)as(s & Cut & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Cut))as Step.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ At ReachT)as AtT;pose proof(Yn _ _ _ _ _ _ AtT Step)as AtS.
destruct(YktV start s caller call wd Cs AtS Rest Here Which)as(owner & Owner & Local).
destruct(YlEt t s(w2n bo+88) (YN _ _ Cs _ _ AtT)Ft Step)as(hp & H & Low & HpCap).
pose proof(Prefix block t s call caller wd bo pl arr n mark At Path ReachT Cut Rest Here Which Pl Ptr Bt Ft Room Before Below V)as F0.
destruct(YhQN input ctxt s0 k block call caller wd pl D Sites At Path Here Pl)as(Front2 & Key2).
apply(YiFz input ctxt s0 k owner s call caller wd hp(Yaaf pl arr mark n)
D Sites Values0 Owner Local Rest Here Which H HpCap);[|exact F0].
intros a Cell;destruct(YlNJ start pl arr mark n Front2 Key2 Fits Room a Cell)as(F1 & K & Old).
split;[exact F1|split;[exact K|lia]].
 }
destruct Preserved as(_ & CountWord & _).
assert(Paid:Qdx.YbV caller call(YI call+price)).
{ unfold call;apply QcSp.Yiu9;[exact Mc|].
intros body ls rt Enter.
pose proof Enter as(vs & A & Look & Tick).
change(extra.OPT_MMAP(eval caller)wd=Some vs)in A;unfold wd in A.
assert(ReadEx:exists value,eval caller(YkL(strlit "pl")56)=Some value)by(cbn[extra.OPT_MMAP]in A;destruct(eval caller(Var Global YU0));[|discriminate A];destruct(eval caller(YkL(strlit "pl")56))as[v0|]eqn:Hv0;[exists v0;reflexivity|discriminate A]).
destruct ReadEx as(value & Read).
destruct(Yhm _ _ _ Read)as(w & ->).
destruct(YJV _ _ _ _ Read)as(x & X & W).
unfold Ya in X;rewrite Pl in X;injection X as <-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold Yj in W;rewrite CountWord in W;injection W as <-.
assert(opt_mmap3:forall (A0 B0:Type)(f:A0->option B0)(x0 y0 z0:A0)(a0 b0:B0)(vs0:list B0),f x0=Some a0 ->f y0=Some b0 ->extra.OPT_MMAP f[x0;y0;z0]=Some vs0 ->exists c0,extra.OPT_MMAP f[x0;y0;z0]=Some[a0;b0;c0])by(intros A0 B0 f0 x0 y0 z0 a0 b0 vs0 X0 Y0;cbn[extra.OPT_MMAP];rewrite X0,Y0;destruct(f0 z0)as[c0|];[intros _;exists c0;reflexivity|discriminate]).
destruct(opt_mmap3 _ _(eval caller) (Var Global YU0) (YkL(strlit "pl")56) (Var Local(strlit "wroot"))_ _ _ Ptr Read A)as(out & Args).
destruct(YpR caller _ _ _ _ _ _ _ _ _(proj1 Mc)builder_decl Enter Args)as(Body & Bind);subst body;subst ls.
assert(Eq:price=CountedTrie.ridge_work 710000 Qb7E.set_price EndDigest.price)by(vm_cast_no_check(eq_refl price)).
lazymatch goal with |- Qdx.YbV ?e _ _=>set(entry:=e)in * end.
assert(NE:Ya entry(strlit "n")(n2w n))by reflexivity.
rewrite Eq;refine(EndIndexed.fund start M B U P Live SetFee RootFee entry n 710000 Mc _ NE Small
 ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))).
unfold call in R.
eapply reached_child;[exact R|eapply called_run;exact Enter]. }
exact(Paid r result cost).
Qed.
End EndWD_small.
Module Marks20.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps SourceSemantics Ast Qdx Qa5 QhQ QU QaH QdG.
Import Qay Qdt QT QN QQ Qb3 Qiz Qi2 QtJ Qa0 Qyy QNP QNp Qo9 Qaq2 Qb6 Qaxk Qdn Qb0 Qxn Qu1 QJ.
Import QUn QBx QhZ Qgi Qgl Qqf QLz QaUV Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU Qa84 Qa7O Qbvz Qh4 Qb0 Qaa QcSh QcA5 Qcfi QcSi.
Import TightMarks.
Section Marks.
Variable wd_price:N.
Definition YbX9(p:prog 64):option N:=if wd_site p then Some(YI p+wd_price)else
 if tx_site p then Some(YI p+EndIndexed.price)else others p.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->EndIndexed.both base ->Ycj QG.entry_call base EndWD.call(YI EndWD.call+wd_price) ->Ycj root start Y41 YbHF ->Ycj root start YyD LedgerBloom.bloom_call_price ->
Yafd root start cost ->forall p n,
region_quote YbX9 silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Both WD Hash Bloom Calls p0 n0 Quote.
refine(Yabo YbX9 silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YbX9 in Q.
destruct(wd_site q)eqn:D.
{ injection Q as <-;pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 wd_site _ _ _ _(proj1 M)Site D)as Is;change(List.In q(YeS wd_site QG.entry_call))in Is;rewrite withdrawals in Is;destruct Is as[<-|[]].
exact(WD s r t k Site Ms E Ok W). }
destruct(tx_site q)eqn:T.
{ injection Q as <-;pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 tx_site _ _ _ _(proj1 M)Site T)as Is;change(List.In q(YeS tx_site QG.entry_call))in Is;rewrite transactions in Is;unfold pair in Is;destruct Is as[<-|[<-|[]]];exact(Both _ _ s r t k Site Ms E Ok W). }
unfold others in Q;destruct(YCB q)eqn:Mk.
2:{ destruct(YaFN q)eqn:Hq;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YaFN _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeS YaFN QG.entry_call))in Is;rewrite YhLt in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as <-.
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Marks.
End Marks20.
From Candidate Require Import ProofBatch0172RateFix.

Module TightStateRootWS.

Module Sites.
Import Base Classical string finite_map words alignment lemmas extra mlstring asm panLang panSem panProps Ast SourceSemantics QN QT QU QaC Qat QQ QaP.
Import QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds QY Qd0 QaI QgP Qea Qud Qbs QbI.
Import QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv.
Import Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY.
Import QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag QvI Qa0K Qae QeS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition observe (p:prog 64) : bool :=
  match p with
  | DecCall _ _ f _ _ =>
      orb (bool_decide (f=strlit "htab_item"))
          (bool_decide (f=strlit "ws_get_account_optional"))
  | _ => false
  end.

Definition safe {F} root (start:state 64 F) :=
  forall p s, reached root start p s ->
    observe p=true -> Qh4.has_heap s.

Lemma entry {F} (start:state 64 F) :
  mapped start -> base_addr start=n2w 2701131776 ->
  YC QG.entry_call start 0 -> YB QG.entry_call start 0 ->
  safe QG.entry_call start.
Proof.
  intros M B U P p s Site Mark.
  assert (A:Y7 s).
  { refine (YkX observe start s p 0 _ _ eq_refl eq_refl _ _ _
              M B U P Mark Site (N.le_0_l _)).
    - vm_cast_no_check (eq_refl true).
    - vm_cast_no_check (eq_refl true).
    - vm_cast_no_check (eq_refl true).
    - destruct tag; reflexivity.
    - intros tag tail; destruct tag; reflexivity. }
  destruct A as (h & fp & sp & (Ph & _) & Low & High & _).
  exists (w2n h), h.
  split; [exact Ph|split; [apply N.le_refl|exact High]].
Qed.
End Sites.

Import Base Classical words lemmas finite_map string mlstring panLang panSem asm Ast panProps Qa0 QU QT Qb6 Qu6 QQ QN Qdt Qdn QmE.
Import QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH extra SourceSemantics QVB QSI QS9 QGy QVA Qsx Qfi Qrp QTR QfX.
Import QpK Qp0 QTQ list QeI QtV Qfb QhZ Qu1 QHX Qml QDs Qut QqF QqE QUn QBx Qpc QXV Qkz QxP QkE.
Import QLl QZH Qd3 QY QpJ QwN Qq4 QqN Qqt Qq6 QM9 Qdx QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1.
Import QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk Qa0K QbVK Qh4 QcR0.
Import QcRZ QQI Q6l QcRt QcoM QdXh QdgS QdXj.
Import ListNotations.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst source_work root_lookup.
Local Abbreviation replay := (Yh guestFn_compute_state_root).
Local Abbreviation old := (AlignedWalk.rate).
Local Abbreviation za := (AlignedRoot.root_paid).
Local Abbreviation lim := (QcAZ.YbI0).

Definition Yc67 : N := SignerFix.lean_rate.
Definition prices := QLz.over QdXj.sharper.

Lemma prices_eq : prices = QLz.over QdXj.sharper.
Proof. reflexivity. Qed.

Definition lookup_quote (c:N) :=
  QIB.grow c (Qade.op_rows ReadFix.seed) Qade.op_loops
    100%nat [] (Yh guestFn_ws_get_account_optional).

Local Opaque QIB.grow Qade.op_rows Qade.op_loops
  ReadFix.seed SignerFix.ws_fee.

Lemma lookup_ok : lookup_quote Yc67 = Some SignerFix.ws_fee.
Proof. vm_cast_no_check (eq_refl (Some SignerFix.ws_fee)). Qed.

Lemma lookup_old : lookup_quote old = Some SignerFix.ws_fee.
Proof. vm_cast_no_check (eq_refl (Some SignerFix.ws_fee)). Qed.

Definition first :=
  [(strlit "ws_get_account_optional", SignerFix.ws_fee)].

Definition wrappers :=
  [strlit "ws_storage_root_of"; strlit "cache_get_root"].

Definition table := Eval vm_compute in
  match QnC.paid_table prices first wrappers with
  | Some l => l
  | None => []
  end.

Local Opaque prices table QnC.paid_table QnC.paid_quote.

Lemma table_ok : QnC.paid_table prices first wrappers = Some table.
Proof. vm_cast_no_check (eq_refl (Some table)). Qed.

Lemma table_sound {F} root (start:state 64 F) :
  Ykr root start prices ->
  QnC.Yfq Yc67 root start (QnC.Ydb table).
Proof.
  intro Env.
  refine (QnC.Ycu9 Yc67 root start prices wrappers
    Env first table _ table_ok).
  unfold first.
  refine (QnC.YLy Yc67 root start []
    (strlit "ws_get_account_optional") SignerFix.ws_fee _ _).
  - intros f ps b sh n D Q.
    unfold QnC.Ydb in Q. discriminate Q.
  - intros ps b sh D.
    rewrite Qb0O.ws_decl in D.
    injection D as _ <- _.
    intros s R M H.
    exact (QIB.grow_ok Yc67 _ _ root start
      (Qade.op_rows_hold root start _ (ReadFix.seed_ok root start))
      (Qade.op_loops_hold root start)
      100%nat _ [] _ s lookup_ok R M H (Qnj.knows_none F s)).
Qed.

Definition body_price f :=
  match FLOOKUP Yi f with
  | Some (_, (p,_)) =>
      if Sites.observe p then QnC.Ydb table f else None
  | None => None
  end.

Local Opaque QnC.Ydb Sites.observe.

Lemma body_sound {F} root (start:state 64 F) :
  Sites.safe root start ->
  QnC.Yfq Yc67 root start (QnC.Ydb table) ->
  forall f ps p sh n s,
    FLOOKUP Yi f=Some (ps,(p,sh)) ->
    body_price f=Some n ->
    reached root start p s -> mapped s ->
    Qa0K.pays Yc67 s p n.
Proof.
  intros Safe T f ps p sh n s D Q R M.
  unfold body_price in Q.
  rewrite D in Q.
  destruct (Sites.observe p) eqn:O; [|discriminate Q].
  exact (QcRu.shifted _ _ _ _
    (T f ps p sh n D Q s R M (Safe p s R O))).
Qed.

Definition literal (f:mlstring) (args:list (exp 64))
  : option (word 64) :=
  match args with
  | [panLang.Const w] =>
      if bool_decide (f=QIB.alloc_name) then Some w else None
  | _ => None
  end.

Lemma literal_ok f args w :
  literal f args=Some w ->
  f=QIB.alloc_name /\ args=[panLang.Const w].
Proof.
  unfold literal; intro H.
  destruct args as [|a [|x xs]]; [discriminate H| |destruct a; discriminate H].
  destruct a; try discriminate H.
  destruct (bool_decide (f=QIB.alloc_name)) eqn:E;
    [|discriminate H].
  apply bool_decide_spec in E.
  injection H as <-.
  split; [exact E|reflexivity].
Qed.

Fixpoint row_quote (fuel:nat) (p:prog 64) : option N :=
  match fuel with
  | O => None
  | S fuel =>
    if EncodingCredit.has_encoding p then
      match p with
      | Dec _ _ _ b =>
          Qh4.plus (Some (YI p)) (row_quote fuel b)
      | Seq a b =>
          Qh4.plus (Some 1)
            (Qh4.plus (row_quote fuel a) (row_quote fuel b))
      | If _ a b =>
          match row_quote fuel a, row_quote fuel b with
          | Some x, Some y => Some (YI p+N.max x y)
          | _, _ => None
          end
      | DecCall y sh f args b =>
          match literal f args with
          | Some w =>
              if Qh4.floor_ok (DecCall y sh f args panLang.Skip)
              then Qh4.plus (Some (YI p))
                (Qh4.plus (prices f)
                  (option_map (fun n => n-Yc67*w2n w)
                    (row_quote fuel b)))
              else None
          | None =>
              Qh4.plus (Some (YI p))
                (Qh4.plus
                  (Qh4.YauO prices (QnC.Ydb table) f)
                  (row_quote fuel b))
          end
      | _ => None
      end
    else QnC.paid_quote prices table p
  end.

Local Opaque literal EncodingCredit.has_encoding
  Qh4.floor_ok Qh4.YauO.

Lemma row_sound {F} root (start:state 64 F) :
  Ykr root start prices ->
  QnC.Yfq Yc67 root start (QnC.Ydb table) ->
  forall fuel p n,
    row_quote fuel p=Some n ->
    Qh4.Ych Yc67 root start p n.
Proof.
  intros Env T fuel.
  induction fuel as [|fuel IH]; intros p n Q;
    [discriminate Q|cbn [row_quote] in Q].
  destruct (EncodingCredit.has_encoding p);
    [|exact (QnC.paid_quote_ok Yc67 root start
      prices table p n Env T Q)].
  destruct p as
    [|y sh e p|vk y e|y op es|d e|d e|d e
     |p1 p2|e p1 p2|e p| | |kind f args|y sh f args p
     |f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];
    try discriminate Q.
  - apply Qh4.Ykq in Q as (x & z & [= <-] & Q & ->).
    apply Qh4.paid_dec.
    exact (IH _ _ Q).
  - apply Qh4.Ykq in Q as (x & z & [= <-] & Q & ->).
    apply Qh4.Ykq in Q as (a & b & A & B & ->).
    apply Qh4.paid_seq; [exact (IH _ _ A)|exact (IH _ _ B)].
  - destruct (row_quote fuel p1) as [a|] eqn:A;
      [|discriminate Q].
    destruct (row_quote fuel p2) as [b|] eqn:B;
      [|discriminate Q].
    injection Q as <-.
    apply Qh4.Yb5J; [exact (IH _ _ A)|exact (IH _ _ B)].
  - destruct (literal f args) as [w|] eqn:L.
    + apply literal_ok in L as [-> ->].
      destruct (Qh4.floor_ok _) eqn:Fl; [|discriminate Q].
      apply Qh4.Ykq in Q as (x & z & [= <-] & Q & ->).
      apply Qh4.Ykq in Q as (a & b & A & B & ->).
      destruct (row_quote fuel p) as [m|] eqn:K;
        [|discriminate B].
      cbn [option_map] in B.
      injection B as <-.
      intros s R M H.
      refine (QIB.at_grow Yc67 (w2n w) s y sh QIB.alloc_name
        [panLang.Const w] p a m M H _ Fl _ _).
      * intros body ls rt En.
        exact (Qa0K.call_cost root start prices Env
          _ _ _ s a body ls rt R M A
          (bound_run _ _ _ _ _ _ _ _ _ En) En).
      * intros body ls rt v u En E.
        exact (QIB.alloc_less _ s (panLang.Const w) w
          body ls rt v u M H eq_refl (N.le_refl _) En E).
      * intros u Step Mu Hu _.
        exact (IH _ _ K u
          (reached_child _ _ _ _ _ _ R Step) Mu Hu).
    + apply Qh4.Ykq in Q as (x & z & [= <-] & Q & ->).
      apply Qh4.Ykq in Q as (a & b & A & B & ->).
      apply Qh4.YaPT.
      * exact (Qh4.Y0P Yc67 prices (QnC.Ydb table)
          root start Env T f a A).
      * exact (IH _ _ B).
Qed.

Definition loses (F:Type) (p:prog 64) (d:N) :=
  forall (s t:state 64 F) r,
    mapped s -> evaluate (p,s)=(r,t) ->
    QiZ.successful r ->
    Qa0K.room t+d<=Qa0K.room s.

Lemma loses_flat F p :
  arena_check Qa0K.grows p=true -> loses F p 0.
Proof.
  intros G s t r M E Ok.
  rewrite N.add_0_r.
  unfold Qa0K.room.
  apply N.add_le_mono_l, Qa0K.YbJi.
  exact (Qa0K.flat_grows p s t r G M E Ok).
Qed.

Lemma loses_bind F key sh f args q a b :
  (forall s:state 64 F, mapped s -> Qa0K.takes s f args a) ->
  loses F q b ->
  loses F (DecCall key sh f args q) (a+b).
Proof.
  intros G K s t r M E Ok.
  rewrite evaluate_eqn in E.
  cbn [evaluate_body] in E.
  destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;
    [|injection E as <- <-; destruct Ok].
  destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;
    [|injection E as <- <-; destruct Ok].
  destruct (clock s=?0) eqn:Z;
    [injection E as <- <-; destruct Ok|].
  rewrite ?fix_clock_evaluate in E.
  apply N.eqb_neq in Z.
  assert (En:QJ.entry_call s f args body ls rt)
    by (exists vs; auto).
  destruct (evaluate (body,set_locals ls (dec_clock s)))
    as [o z] eqn:B.
  assert (Mz:mapped z) by exact (YP _ _ _ _ B M).
  destruct o as [res|]; [destruct res|];
    try solve [injection E as <- <-; destruct Ok].
  pose proof (G s M _ _ _ _ _ En B) as D.
  destruct (andb _ _) eqn:Sh;
    [|injection E as <- <-; destruct Ok].
  lazymatch type of E with
  | context [evaluate (q,?entry)] =>
      destruct (evaluate (q,entry)) as [o2 u] eqn:T;
      injection E as <- <-;
      pose proof (K entry u o2 Mz T Ok) as U;
      change (Qa0K.room entry) with (Qa0K.room z) in U;
      change (Qa0K.room u+(a+b)<=Qa0K.room s);
      lia
  end.
Qed.

Local Opaque funding_site funding_args funding_tail YadL YacB.

Lemma tail_shape :
  funding_tail =
    DecCall (strlit "vbuf") One (strlit "alloc")
      [panLang.Const (n2w 96)] YadL.
Proof.
  match goal with
  | |- _ = ?rhs => vm_cast_no_check (eq_refl rhs)
  end.
Qed.

Lemma funding_loses F : loses F funding_site 96.
Proof.
  rewrite funding_shape, tail_shape.
  refine (loses_bind F _ _ _ _ _ 0 96 _ _).
  - intros s M.
    apply Qa0K.grows_takes;
      [exact M|vm_cast_no_check (eq_refl true)].
  - refine (loses_bind F _ _ _ _ _ 96 0 _ _).
    + intros s M.
      assert (D:Qa0K.Yd94 (strlit "alloc")
        [panLang.Const (n2w 96)]=96)
        by (vm_cast_no_check (eq_refl 96)).
      assert (G:Qa0K.grows (strlit "alloc")=true)
        by (vm_cast_no_check (eq_refl true)).
      pose proof (Qa0K.Yfq3 s _
        [panLang.Const (n2w 96)] M G) as A.
      rewrite D in A.
      exact A.
    + apply loses_flat.
      vm_cast_no_check (eq_refl true).
Qed.

Lemma reprice {F} root (start:state 64 F) p c C a b d :
  c<=C ->
  a<=b+(C-c)*d ->
  d<=1+Qa0K.depth ->
  loses F p d ->
  Qa0K.paid c root start p a ->
  Qa0K.paid C root start p b.
Proof.
  intros Le Pay Small Drop P s R M r t k E Nt W.
  pose proof (P s R M r t k E Nt W) as Cost.
  pose proof (Drop s t r M E) as D.
  assert (Base:d<=Qa0K.room s).
  { unfold Qa0K.room.
    exact (N.le_trans _ _ _ Small (N.le_add_r _ _)). }
  set (h:=C-c) in Pay.
  assert (Step:C=c+h) by (unfold h; lia).
  assert (Fail:a+c*Qa0K.room s<=b+C*Qa0K.room s).
  { pose proof (N.mul_le_mono_l _ _ h Base).
    rewrite Step, !N.mul_add_distr_r.
    lia. }
  assert (Live:QiZ.successful r ->
    a+c*Qa0K.room s+C*Qa0K.room t <=
    b+C*Qa0K.room s+c*Qa0K.room t).
  { intro Ok.
    pose proof (N.mul_le_mono_l _ _ h (D Ok)) as H.
    rewrite N.mul_add_distr_l in H.
    rewrite Step, !N.mul_add_distr_r.
    lia. }
  destruct r as [[]|]; cbn [Qa0K.left] in *; try lia;
    specialize (Live I); lia.
Qed.

Local Opaque body_price row_quote Qa0K.heap_quote QbVK.paying
  AlignedRoot.root_paid AlignedWalk.rate QcRZ.from_base
  YEj YWX account_row YaCV Ybc4 slot_row pass_cost Yc9Z.

Local Abbreviation old_quote :=
  (fun m p => Qa0K.heap_quote old prices m (QbVK.paying za) p).

Local Abbreviation first_quote :=
  (Qa0K.heap_quote Yc67 prices (at_mpt 0) body_price YEj).

Definition r1 := Eval vm_compute in
  HeapPairing.value first_quote.

Definition r3 := Eval vm_compute in
  HeapPairing.value (row_quote 64%nat YWX).

Definition r4 := Eval vm_compute in
  HeapPairing.value (row_quote 64%nat account_row).

Local Abbreviation final_quote :=
  (Qa0K.heap_quote Yc67 prices no_marks (QbVK.paying za) YacB).

Definition last := Eval vm_compute in
  HeapPairing.value final_quote.

Lemma q1 : first_quote=Some r1.
Proof. vm_cast_no_check (eq_refl (Some r1)). Qed.

Lemma q3 : row_quote 64%nat YWX=Some r3.
Proof. vm_cast_no_check (eq_refl (Some r3)). Qed.

Lemma q4 : row_quote 64%nat account_row=Some r4.
Proof. vm_cast_no_check (eq_refl (Some r4)). Qed.

Lemma qe : final_quote=Some last.
Proof. vm_cast_no_check (eq_refl (Some last)). Qed.

Lemma rates : old<=Yc67.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.

Lemma covers : Qco2.witness_rate<=Yc67.
Proof.
  exact (N.le_trans _ _ _ TightStateRoot.rate_covers rates).
Qed.

Lemma initial96 : 96<=1+Qa0K.depth.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.

Lemma enough : QdgS.fee 86<=0+(Yc67-old)*96.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.

Definition cap available :=
  CreditCap.heap_cap_cost available r1 r3 r4
    QcRZ.from_base last lim Yc67.

Definition state_at available :=
  region_quote (mark_at "cap" (cap available))
    no_loops prices replay.

Definition Ybzx : N := Eval vm_compute in
  HeapPairing.value (state_at 0).

Definition root_base :=
  Ybzx+Yc67*(Qa0K.depth+100+1048576).

Definition Yb9J (s:state 64 HostMemory.HostMemory) :=
  root_base+Yc67*QiJ.room s.

Local Opaque CreditCap.heap_cap_cost region_quote
  r1 r3 r4 last Ybzx.

Lemma goal_met : Ybzx<=760000000000000000000.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.

Section Composition.
Context {F:Type} (root:prog 64) (start:state 64 F).

Hypothesis small : lim<2^63.
Hypothesis Counts : YaoX root start lim.
Hypothesis Env : Ykr root start prices.
Hypothesis Rootp :
  Qa0K.paid old root start (Yh guestFn_mpt_root) za.
Hypothesis Fund0 :
  Qa0K.paid old root start QcR0.mpt_in QcRZ.from_base.
Hypothesis Fund :
  Qa0K.paid Yc67 root start QcR0.mpt_in QcRZ.from_base.
Hypothesis Safe : Sites.safe root start.

Let Paying := QbVK.YdTv root start old za Rootp.

Lemma old_plain p n :
  old_quote no_marks p=Some n ->
  Qa0K.paid old root start p n.
Proof.
  intro Q.
  refine (Qa0K.quote_marks old root start prices Env no_marks
    (QbVK.paying za) Paying p n _ Q).
  intros q m I.
  rewrite QdgR.no_regions in I.
  contradiction.
Qed.

Lemma funding_free :
  Qa0K.paid Yc67 root start funding_site 0.
Proof.
  assert (Alloc:prices (strlit "alloc")=Some 84)
    by (vm_cast_no_check (eq_refl (Some 84))).
  assert (Min:prices (strlit "u256_to_be_min")=Some 10000)
    by (vm_cast_no_check (eq_refl (Some 10000))).
  assert (Copy:Qa0K.paid old root start Ybc4 3825909825652).
  { apply old_plain.
    vm_cast_no_check (eq_refl (Some 3825909825652)). }
  assert (Slot:Qa0K.paid old root start slot_row 11661).
  { refine (Qa0K.quote_marks old root start prices Env
      (mslot (Yc9Z old 3825909825652))
      (QbVK.paying za) Paying _ _ _ _).
    - intros q m I.
      rewrite Ye8V in I.
      destruct I as [[= <- <-]|[]].
      exact (Ye8W root start old prices Env Alloc Min _ Copy).
    - vm_cast_no_check (eq_refl (Some 11661)). }
  assert (Rest:Qa0K.paid old root start YaCV 86).
  { apply old_plain.
    vm_cast_no_check (eq_refl (Some 86)). }
  pose proof (QbVK.heap_pass root start lim old
    small Counts 11661 86 Slot Rest) as Pass.
  assert (Tail:Qa0K.paid old root start funding_tail 86).
  { refine (Qa0K.quote_marks old root start prices Env
      (mark_at "pass" (pass_cost 11661 lim 86))
      (QbVK.paying za) Paying _ _ _ _).
    - intros q m I.
      rewrite (proj2 (funding_marks (pass_cost 11661 lim 86))) in I.
      destruct I as [[= <- <-]|[]].
      exact Pass.
    - vm_cast_no_check (eq_refl (Some 86)). }
  exact (reprice root start funding_site old Yc67
    (QdgS.fee 86) 0 96 rates enough initial96
    (funding_loses F)
    (QdgS.funded_site root start old Fund0 86 Tail)).
Qed.

Lemma root_new :
  Qa0K.paid Yc67 root start (Yh guestFn_mpt_root) za.
Proof.
  refine (reprice root start _ old Yc67 za za 0
    rates (N.le_add_r _ _) (N.le_0_l _)
    (loses_flat F _ _) Rootp).
  vm_cast_no_check (eq_refl true).
Qed.

Lemma ws_composed available
  (Space:forall s,
    reached root start YXb s -> Qa0K.room s<=available)
  n : state_at available=Some n -> Ycj root start replay n.
Proof.
  intro Q.
  pose proof (table_sound root start Env) as T.
  assert (Row1:Qa0K.paid Yc67 root start YEj r1).
  { refine (Qa0K.quote_marks Yc67 root start prices Env
      (at_mpt 0) body_price
      (body_sound root start Safe T) _ _ _ q1).
    intros q m I.
    rewrite (proj1 (funding_marks 0)) in I.
    destruct I as [[= <- <-]|[]].
    exact funding_free. }
  assert (O3:Sites.observe YWX=true)
    by (vm_cast_no_check (eq_refl true)).
  assert (O4:Sites.observe account_row=true)
    by (vm_cast_no_check (eq_refl true)).
  pose proof (row_sound root start Env T 64%nat) as Sound.
  assert (Row3:Qa0K.paid Yc67 root start YWX r3).
  { intros s R M.
    exact (QcRu.shifted _ _ _ _
      (Sound _ _ q3 s R M (Safe _ _ R O3))). }
  assert (Row4:Qa0K.paid Yc67 root start account_row r4).
  { intros s R M.
    exact (QcRu.shifted _ _ _ _
      (Sound _ _ q4 s R M (Safe _ _ R O4))). }
  assert (Last:Qa0K.paid Yc67 root start YacB last).
  { refine (Qa0K.quote_marks Yc67 root start prices Env no_marks
      (QbVK.paying za)
      (QbVK.YdTv root start Yc67 za root_new) _ _ _ qe).
    intros q m I.
    rewrite QdgR.no_regions in I.
    contradiction. }
  pose proof (CreditCap.heap_cap_paid root start lim Yc67
    QcRZ.from_base available small Counts Fund Space
    r1 r3 r4 last Row1 Row3 Row4 Last) as Paid.
  unfold state_at in Q.
  refine (Y4f root start _ _ replay n Env _ Q).
  apply Y3M.
  intros q m I.
  rewrite (proj2 (QbVK.heap_root_marks 0 (cap available))) in I.
  destruct I as [[= <- <-]|[]].
  intros s x y k R M.
  exact (Paid s x y k R M).
Qed.

End Composition.

Import ffi Challenge NatE SubmissionModel Observations GasLimit HostMemory Submission QG QMT.
Import Qaj QBz QMd Qb0 Qjw Qbj QEW Qam Qgi Qgl Qqf QQe QQj Qco2 QRR QhM QLz QRX QczG Q8C QcR2.
Import Qau QdC QcB QcAG QbVO QiJ.
Open Scope N_scope.

Local Opaque evaluate_decls state_at.

Lemma YhGX : dead_cost replay<=Ybzx.
Proof. apply N.leb_le. vm_cast_no_check (eq_refl true). Qed.

Definition fits_bucket n :=
  match state_at n with
  | Some k => k =? Ybzx+Yc67*n
  | None => false
  end.

Lemma sizes :
  List.forallb
    (fun i => fits_bucket (N.of_nat i*1048576))
    (List.seq 0 257)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma bucket_price x :
  state_at (TightStateRoot.space x)=
    Some (Ybzx+Yc67*TightStateRoot.space x).
Proof.
  assert (L:TightStateRoot.bucket x<=256).
  { unfold TightStateRoot.bucket.
    pose proof (N.Div0.div_le_mono _ _ 1048576
      (N.le_min_r (x+Qa0K.depth+100)
        (251658241+Qa0K.depth))) as A.
    change ((251658241+Qa0K.depth)/1048576) with 241 in A.
    lia. }
  pose proof sizes as S.
  rewrite List.forallb_forall in S.
  specialize (S (N.to_nat (TightStateRoot.bucket x))
    ltac:(apply List.in_seq; lia)).
  rewrite N2Nat.id in S.
  unfold TightStateRoot.space.
  unfold fits_bucket in S.
  destruct (state_at (TightStateRoot.bucket x*1048576))
    as [k|]; [apply N.eqb_eq in S; now subst|discriminate S].
Qed.

Theorem state_root_low :
  covered_starts (fun _ _ s0 k => forall s,
    reached QG.entry_call (set_clock k s0) YO8 s ->
    mapped s -> has_heap s ->
    Ycj YO8 s replay (Yb9J s)).
Proof.
  refine (Yb9 _ _ _
    (YaI _ _ (YaI _ _ Yh1 Ydh)
      (YaI _ _ QdXj.YicK
        (YaI _ _ QdXj.Ylbf
          (YaI _ _ (QcR0.funded_mpt old TightStateRoot.rate_covers)
            (YaI _ _ (QcR0.funded_mpt Yc67 covers)
              AlignedRoot.root_heap_paid)))))).
  intros input ctxt s0 k
    ((D & Facts) & Counts & Env & F0 & F1 & Rootp)
    s Site Ms H en r t j At0 M E Good Work.
  pose proof (Yn _ _ _ _ _ _ Site At0) as At.
  set (x:=QiJ.room s).
  destruct (TightStateRoot.YhPA x) as [Lo Hi].
  assert (Price:Ybzx+Yc67*TightStateRoot.space x<=Yb9J s).
  { unfold Yb9J, root_base.
    unfold x in *.
    pose proof (N.mul_le_mono_l _ _ Yc67 Hi) as A.
    rewrite !N.mul_add_distr_l in A.
    rewrite !N.mul_add_distr_l.
    lia. }
  refine (N.le_trans _ _ _ _ Price).
  destruct (N.eq_dec (clock en) 0) as [Z|Live].
  - rewrite Ybn in Work.
    exact (N.le_trans _ _ _ (YaNp _ _ en j Z Work)
      (N.le_trans _ _ _ YhGX (N.le_add_r _ _))).
  - unfold start_setup in D.
    unfold Ygu in Facts.
    cbv zeta in Facts.
    destruct Facts as (M0 & Tags & _).
    pose proof (Yad _ _ _ D) as B.
    destruct (YhG (set_clock k s0) M0 B
      (YhK _ (proj1 M0) Tags)) as (Un & P).
    assert (Live1:1<=clock en) by lia.
    refine (ws_composed replay en _ (Counts en At Live1) _ _ _ _ _
      (TightStateRoot.space x) _ _ (bucket_price x)
      en r t j (reached_root _ _) M E Good Work).
    + reflexivity.
    + intros f ps p sh n D0 Q s1 r1' t1 i As.
      rewrite prices_eq in Q.
      exact (Env f ps p sh n D0 Q s1 r1' t1 i
        (Yn _ _ _ _ _ _ At As)).
    + intros s1 As.
      exact (Rootp s1 (Yn _ _ _ _ _ _ At As)).
    + intros s1 As M1.
      exact (QcRu.shifted _ _ _ _
        (F0 s1 (Yn _ _ _ _ _ _ At As) M1)).
    + intros s1 As M1.
      exact (QcRu.shifted _ _ _ _
        (F1 s1 (Yn _ _ _ _ _ _ At As) M1)).
    + intros p u R O.
      exact (Sites.entry _ M0 B Un P p u
        (Yn _ _ _ _ _ _ At R) O).
    + intros s1 As.
      refine (N.le_trans _ _ _ _ Lo).
      apply N.min_glb.
      * pose proof (QdXl.tail_blocks s s1 Ms H
          (Yn _ _ _ _ _ _ At0 As)) as Bound.
        unfold Qa0K.room, Qa0K.lift, x, QiJ.room in *.
        destruct (N.ltb _ _); lia.
      * apply YfzU.
        exact (YfzP _ s1 0 M0 B Un P (N.le_0_l _)
          (Yn _ _ _ _ _ _ At As)).
Qed.

End TightStateRootWS.

Module TightEnd20.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps SourceSemantics Ast Qdx Qa5 QhQ QU QaH QdG.
Import Qay Qdt QT QN QQ Qb3 Qiz Qi2 QtJ Qa0 Qyy QNP QNp Qo9 Qaq2 Qb6 Qaxk Qdn Qb0 Qxn Qu1 QJ.
Import QUn QBx QhZ Qgi Qgl Qqf QLz QaUV Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU Qa84 Qa7O Qbvz QbVO Qb7H Qaa Qh4 QiJ QdXX QcA5 TightMarks.
Local Opaque marked_open region_quote.

Definition end_rate_floor:=TightStateRootWS.Yc67.
Definition base_fixed:=TightEnd.base_fixed.
Definition final_sites:=TightEnd.final_sites.
Definition wd_price(wide:bool):=if wide then EndWD.price else EndWD_small.price.
Definition YbGJ(wide:bool):N:=base_fixed+2*EndIndexed.price+wd_price wide.

Lemma marks_ok wide:
  marked_open (Marks20.YbX9 (wd_price wide))
    (fun _ _=>None) known_symbol YO8=Some(YbGJ wide,final_sites).
Proof.
  destruct wide;
  match goal with
  | |- _ = ?rhs => vm_cast_no_check(eq_refl rhs)
  end.
Qed.

Section Mode.
Variable wide:bool.
Local Abbreviation mark20:=(Marks20.YbX9 (wd_price wide)).
Local Abbreviation subtotal:=(YbGJ wide).

Theorem Yetm cost:
  region_quote mark20 silent(known_env cost)YO8=
    Some(open_value cost(subtotal,final_sites)).
Proof.
  refine(marked_correct _ _ _ _ _ _ _ _ _ _ (marks_ok wide)).
  - intros g b t H;discriminate H.
  - intro f;unfold known_symbol,known_env;
    destruct(existsb _ _);[apply named_quote|apply Yaew].
Qed.

Definition end_allowance c:=
  open_value
    (YdRA c (c Yffz) TightStateRootWS.root_base)
    (subtotal,final_sites).

Lemma YlqW c n m:
  open_value(YdRA c n m)(subtotal,final_sites)=
  subtotal+(c(strlit "build_block_access_list_rlp")+
    (c(strlit "validate_block_access_list_gas_limit")+(m+0))).
Proof. reflexivity. Qed.

Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Both:EndIndexed.both start.
Hypothesis Hash:Ycj root start Qcfi.Y41 QcSi.YbHF.
Hypothesis Bloom:Ycj root start YyD LedgerBloom.bloom_call_price.
Hypothesis Calls:Yafd root start c.
Hypothesis WD:Ycj root start EndWD.call(YI EndWD.call+wd_price wide).

Hypothesis Z:
  forall s,reached root start YO8 s->mapped s->has_heap s->
  Ycj YO8 s(Yh guestFn_compute_state_root)(TightStateRootWS.Yb9J s).

Definition local_fee s:=
  YdRA c (c Yffz) (TightStateRootWS.Yb9J s).

Lemma priced_calls s:
  reached root start YO8 s ->mapped s ->has_heap s ->
  Yafd YO8 s(local_fee s).
Proof.
  intros Site Map Heap f ps p sh In Decl;unfold local_fee,YdRA.
  destruct(bool_decide(f=Yffz))eqn:H.
  - apply bool_decide_spec in H;subst f;
    exact(YcWA start s Site _ _(Calls _ _ _ _ In Decl)).
  - destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
    + apply bool_decide_spec in J;subst f.
      assert(D:FLOOKUP Yi(strlit "compute_state_root")=
        Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by
        (vm_cast_no_check(eq_refl
          (Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One))))).
      rewrite D in Decl;injection Decl as _ <- _;
      exact(Z s Site Map Heap).
    + exact(YcWA start s Site _ _(Calls _ _ _ _ In Decl)).
Qed.

Theorem finish_paid C:
  end_rate_floor<=C ->
  Qco6.finish_paid C root start YO8(end_allowance c).
Proof.
  intros Big s At Map H r t j E Nt W.
  pose proof(Marks20.priced_local (wd_price wide)
    start YO8 s(local_fee s)At M Both WD
    (YcWA start s At _ _ Hash)
    (YcWA start s At _ _ Bloom)
    (priced_calls s At Map H)_ _(Yetm(local_fee s))
    s r t j(reached_root _ _)Map E Nt W)as Cost.
  refine(N.le_trans _ _ _ Cost _).
  unfold end_rate_floor in Big;unfold end_allowance,local_fee;
  rewrite !YlqW;unfold TightStateRootWS.Yb9J.
  pose proof(N.mul_le_mono_r _ _ (room s) Big);lia.
Qed.

End EndPrice.
End Mode.

Definition end_allowance_small:=end_allowance false.
Definition end_allowance_wide:=end_allowance true.

Definition fixed_intercept_small:=Eval vm_compute in YbGJ false+TightStateRootWS.root_base.

Definition fixed_intercept_wide:=Eval vm_compute in YbGJ true+TightStateRootWS.root_base.

Theorem covered_finish_small C:end_rate_floor<=C ->
  covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
    QbVS.Ycbd start ->forall c,Yafd QG.entry_call start c ->
    Qco6.finish_paid C QG.entry_call start YO8(end_allowance_small c)).
Proof.
  intro Big.
  refine(Yb9 _ _ _(YaI _ _ QhM.Ydh(YaI _ _
    (QdX2.YicF 17 ltac:(lia)(Qb6F.YcMI QhM.Ydh QkJ.Yf7))
    (YaI _ _ LedgerBloom.covered(YaI _ _ EndWD_small.covered
      (YaI _ _ TightStateRootWS.state_root_low EndIndexed.covered)))))).
  intros input ctxt s0 k(Facts&Hash&Bloom&WD&RootPrice&Both)
    start Small c Calls.
  unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M&_).
  exact(finish_paid false start c M Both Hash Bloom Calls
    (WD Small) RootPrice C Big).
Qed.

Theorem covered_finish_wide C:end_rate_floor<=C ->
  covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
    forall c,Yafd QG.entry_call start c ->
    Qco6.finish_paid C QG.entry_call start YO8(end_allowance_wide c)).
Proof.
  intro Big.
  refine(Yb9 _ _ _(YaI _ _ QhM.Ydh(YaI _ _
    (QdX2.YicF 17 ltac:(lia)(Qb6F.YcMI QhM.Ydh QkJ.Yf7))
    (YaI _ _ LedgerBloom.covered(YaI _ _ EndWD.covered
      (YaI _ _ TightStateRootWS.state_root_low EndIndexed.covered)))))).
  intros input ctxt s0 k(Facts&Hash&Bloom&WD&RootPrice&Both)
    start c Calls.
  unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M&_).
  exact(finish_paid true start c M Both Hash Bloom Calls
    WD RootPrice C Big).
Qed.

End TightEnd20.
