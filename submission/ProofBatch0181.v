From Candidate Require Import ProofBatch0180 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0001 ProofBatch0034 ProofBatch0044 ProofBatch0039 ProofBatch0020 ProofBatch0041 ProofBatch0043 ProofBatch0019 ProofBatch0018 ProofBatch0024 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0052 ProofBatch0014 ProofBatch0004 ProofBatch0002 ProofBatch0059 ProofBatch0023 ProofBatch0003 ProofBatch0038 ProofBatch0046 ProofBatch0078 ProofBatch0047 ProofBatch0036 ProofBatch0035 ProofBatch0029 ProofBatch0106 ProofBatch0075 ProofBatch0022 ProofBatch0012 ProofBatch0025 ProofBatch0045 ProofBatch0053 ProofBatch0069 ProofBatch0074 ProofBatch0054 ProofBatch0006 ProofBatch0011 ProofBatch0070 ProofBatch0040 ProofBatch0021 ProofBatch0026 ProofBatch0028 ProofBatch0055 ProofBatch0065 ProofBatch0085 ProofBatch0093 ProofBatch0128 ProofBatch0130 ProofBatch0076 ProofBatch0051 ProofBatch0060 ProofBatch0134 ProofBatch0061 ProofBatch0139 ProofBatch0067 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0125 ProofBatch0135 ProofBatch0062 ProofBatch0140 ProofBatch0037 ProofBatch0073 ProofBatch0080 ProofBatch0057 ProofBatch0089 ProofBatch0151 ProofBatch0058 ProofBatch0072 ProofBatch0105 ProofBatch0156 ProofBatch0158 ProofBatch0079 ProofBatch0088 ProofBatch0159 ProofBatch0169 ProofBatch0008 ProofBatch0010 ProofBatch0005 ProofBatch0017 ProofBatch0042 ProofBatch0032 ProofBatch0155 ProofBatch0174 ProofBatch0162 ProofBatch0161 ProofBatch0168 ProofBatch0172 ProofBatch0163 ProofBatch0173 ProofBatch0118 ProofBatch0141 ProofBatch0142 ProofBatch0129 ProofBatch0126 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0081 ProofBatch0090 ProofBatch0113 ProofBatch0111 ProofBatch0091 ProofBatch0077 ProofBatch0056 ProofBatch0049 ProofBatch0117 ProofBatch0095 ProofBatch0050 ProofBatch0160 ProofBatch0167 ProofBatch0171 ProofBatch0165 ProofBatch0164 ProofBatch0064 ProofBatch0082 ProofBatch0092 ProofBatch0116 ProofBatch0066 ProofBatch0084 ProofBatch0098 ProofBatch0103 ProofBatch0099 ProofBatch0086 ProofBatch0096 ProofBatch0101 ProofBatch0127 ProofBatch0063 ProofBatch0102 ProofBatch0100 ProofBatch0124 ProofBatch0097 ProofBatch0122 ProofBatch0121 ProofBatch0143 ProofBatch0109 ProofBatch0157 ProofBatch0009 ProofBatch0136 ProofBatch0104 ProofBatch0133 ProofBatch0144 ProofBatch0083 ProofBatch0094 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0175 ProofBatch0132 ProofBatch0131 ProofBatch0112 ProofBatch0108 ProofBatch0123 ProofBatch0015 ProofBatch0152 ProofBatch0153 ProofBatch0176 ProofBatch0179 ProofBatch0178.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Basic Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require List Lia Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
Module Qehx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qxp Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QaM QbM Qac QJ QN QG Qak Q1f Qic Qtu QC9 Qms QzX QF0 QY QNr QL1 QfQ QAF Qfy QaT Qau QdIW QCC QdIi QiD QdPn Qdkd.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac Qc6 Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ Qak.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVR QdVU Qdqa QdVL Qdj9 IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qdkm Qehw QehJ QdYD QehK Qehn QdqZ Qehv.
Local Opaque row_quote leaf_rows YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem covered_build_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z ->settled YbB z witness_rate lean_extra Yhj lean_price).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(YlWK Ycw YeF)(Yad _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya0 QG.entry_call(set_clock k s0)YMv).
{ intros ps p sh E;change(fst YMv)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjG.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl7T YbB z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yhj _ Q).
- intros p n Qp;exact(YhI _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YhI _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YhI _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Qehq.index_at_rate YbB z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Qehr.add_at_rate YbB z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>Yldz y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Qehm.remove_at_rate YbB z witness_rate lean_extra _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
End Qehx.
Module Qehy.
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
Import QT Qap QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4 Qll QJ QY Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM QaL Qfy QXC QcM QdPi QdPn.
Import HostMemory.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab QcK QcL Qdk Qxp Qak Qaf QdPo QdPr Qyd Qc6.
Import QdWk IRPreSettled QdjC.
Import QGF QehE Qdtt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdrb QehF Qdru QehI QehH.
  Local Opaque Ycz YbB source_work.
Import Qdto QehL QdYD Qdu8 Qehj.
  Definition scan_rate:N:=1650000000000.
Lemma normal_limit:Qehv.lean_price=scan_limit.
Proof. vm_compute;reflexivity. Qed.
Definition low_builder:N:=Eval vm_compute in low_price 0 pair_flat.
Definition low_both:N:=Eval vm_compute in Ymaa+(YE account_loop+row_fee)/128+1.
Print low_both.
Lemma scan_linear m d:128*m<=d ->low_price m(pair_flat+Ymaa*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YE account_loop+row_fee<=(low_both-Ymaa)*128)by(vm_compute;discriminate).
assert(V:Ymaa<=low_both)by(vm_compute;discriminate).
change low_builder with(low_price 0 pair_flat);unfold low_price.
revert U V;generalize(YE account_loop+row_fee)low_both Ymaa;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->forall d,(forall z,reached Yaf sys YjD z ->room sys<=room z+d) -> (forall z,reached Yaf sys YbB z ->room sys<=room z+d) ->Ybv scan_rate Yaf sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(transaction_taken Ycw YeF) (Yad _ _(Yb5s Ycw YeF)(Yad _ _ economical_rate(Yad _ _(Qehx.covered_build_row Ycw YeF)(Yad _ _(Ylzw Ycw YeF)(Yad _ _(Qehl.Ymad Ycw YeF)(Qehi.YmaZ _(Qeht.tx_build_row Ycw YeF)))))))))).
intros input ctxt s0 k(Facts&Accounts&Pair&Rate&Normal&Rows&Tables&Compact)sys Root d Acc Bound s At Ms Hs.
change(reached Yaf sys YjD s)in At;change(Yd8 scan_rate s YjD(low_builder+low_both*d)).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&_&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yao(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yao(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YZk scan_rate s YjD _ _(QehI.low_counted scan_rate s(pair_flat+Ymaa*d)tx acc m ltac:(vm_compute;discriminate)Ms Hs(Rows sys s Root At)Ts Slot Cell _)(scan_linear(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(Qehu.list_tail sys z scan_rate d);[exact Mz|exact Hz|exact(Pair sys z Root Z)|exact(Tables sys z Root Z)|exact(Bound z Z)| | |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YGi QdYD.witness_rate scan_rate x _ _ _ _ Mx Hx _);[vm_compute;first[discriminate|reflexivity]|exact scan_floor|].
exact(YhI _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
rewrite<-normal_limit;intros x r y w Rx Mx Hx E Nm W.
exact(Yljl _ _ _ _ 1600000000000 50000000000 scan_rate scan_floor ltac:(vm_compute;discriminate) (Normal sys z Root Z)x r y w Rx Mx Hx E Nm W).
- intros L Ready x r y w Rx Mx Hx E Nm W.
exact(Yljl _ _ _ _ 1600000000000 50000000000 scan_rate scan_floor ltac:(vm_compute;discriminate) (Compact L sys z Root Z Ready)x r y w Rx Mx Hx E Nm W).
Qed.
  Theorem low_heap_at rate:scan_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->forall d,(forall z,reached Yaf sys YjD z ->room sys<=room z+d) -> (forall z,reached Yaf sys YbB z ->room sys<=room z+d) ->Ybv rate Yaf sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(Ybk _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YGi scan_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End Qehy.
Module Qehz.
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
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo.
Import QJ Qe7 Qap QaO Qhz QaR Qpu Qc6.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import QcM Qw3.
Section Bind.
Context {F:Type} (C:N).
Lemma Ymae root(start:state 64 F)key sh f args q a b d: (forall s body ls rt v z,reached root start(DecCall key sh f args q)s ->mapped s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbY root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Ybv C root start q b ->Ybv C root start(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(Yew _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:YbY root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End Qehz.
Module Qei0.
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
Import QN QT QQ QaP QJ QG Qce QaT QkC QbY Qci Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 QdJP Qdkt QiP Qdku Qdkv Qc6 QcM.
Definition Ymaf {F} root(start:state 64 F):=forall p s,hot p=true ->reached root start p s ->YZ s.
Lemma Ymag {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ymaf QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct hot_tables as(A1&A2&A3&A4).
refine(Yli hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma Ymah {F} root(start:state 64 F)k sh n stride half q:Ymaf root start ->hot(DecCall k sh(strlit "htab_new")(YHS n half)q)=true ->Ybno n stride half=true ->forall s body ls rt v z,reached root start(DecCall k sh(strlit "htab_new")(YHS n half)q)s ->mapped s ->QJ.entry_call s(strlit "htab_new")(YHS n half)body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+Yau stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms(vs&A&L&_)New.
destruct(Sites _ _ Target R)as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[YHS extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkVi in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkVh en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
rewrite(Yvq z h1(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Yvq s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qei0.
Module Qei1.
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
Import Qau Qa8 QaP QaM QJ Qab Qxb Qiz QzM.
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
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qu8 Qnq QIw QW2 QL1 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcrn QOY Qt9 QSO Qcsi Qcsc QuD QF1 QAm QkT.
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
Import QN QaM Qp9 QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qt9 Qcv8 Qcv9 QAK QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QkT QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D QSY QUJ Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import Q7v Q2P QK4 Qc3c QkT QUT QzM Q6g QcvA QSY.
Import Qbs QFk QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qce Qhf Qfw QWD QiP QcGA Qr0 Qap QaR.
Import QaX Q4l QVe Qb11 Qic QdDV Qd9B QdDW QUJ QdOe QdPP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QdPD Qgf QdPK QbY QdPQ QdSU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdVx.
Import QdWh Qw3 QdWp Qehz Qei0 Qdku Qce.
Definition YY1(args:list(exp 64)) (n h:N):bool:=match args with|panLang.Const x::panLang.Const y::nil=>N.eqb(w2n x)n&&N.eqb(w2n y) (2*h) |_=>false end.
Lemma Ymai args n h:YY1 args n h=true ->args=YHS n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[YY1];rewrite Bool.andb_true_iff,!N.eqb_eq;intros[A B].
unfold YHS;rewrite<-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition Ymaj k sh f args(q:prog 64):option N:=if hot(DecCall k sh f args q)then if YY1 args 20 32 then Some 4248 else if YY1 args 52 8 then Some 1720 else None else None.
Lemma Ymak {F} C root(start:state 64 F)k sh f args q a b d:Ymaf root start ->Ymaj k sh f args q=Some d -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbY root start body a) ->floor_ok(DecCall k sh f args panLang.Skip)=true ->Ybv C root start q b ->Ybv C root start(DecCall k sh f args q) (YE(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply Ymae;unfold Ymaj in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new")by(unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(YY1 _ _ _)eqn:A in G.
- injection G as<-;apply Ymai in A;subst args.
exact(Ymah _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(YY1 _ _ _)eqn:D in G;[|discriminate].
injection G as<-;apply Ymai in D;subst args.
exact(Ymah _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End Qei1.
Module Qei2.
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
Import Qau Qa8 QaP QaM Qcz QJ Qab Qxb Qiz.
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
Import Qic Qtu QC9 Qms QzX QF0 QL1 QfQ QAF Qp9 QOY Qt9 QSO QuD QkT.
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
Import QN QaM Qp9 QcO QJ Qab QV6 Qt9 QOY Qic Qtu QfQ Q7K Q45 QIg QCd QuD QkT Qd3i Qd3h Qd3Z QSY QUJ QdC7 Qfa.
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
Import Q7v Q2P QK4 Qc3c QkT QUT Q6g QcvA QSY.
Import Qbs QFk QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qcz Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 Qap QaR.
Import QaX Q4l QVe Qb11 Qic QUJ QdOe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QfH QdPD Qgf QbY QdPQ QdSU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdVx.
Import QdWh Qw3 QdWp Qei1 Qei0.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=match p with|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a) (if has_loop pivot a then plain b else surcharge b)) |Dec _ _ _ b=>plus(Some(YE p))(surcharge b) |DecCall key sh f args b=>match Ymaj key sh f args b with|Some d=>plus(Some(YE p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b))) |None=>plus(Some(YE p))(plus(match YkVQ prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YE p+flat)else None|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:Ymaf root start.
Hypothesis YNS:forall p n,plain p=Some n ->Ybv C root start p n.
Hypothesis YIK:YhX root start prices.
Hypothesis rate_ok:Ycq C root start rate.
Hypothesis body_ok:Ybv C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ybv C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply YgJ in Q as(x&y& [= <-] &Q& ->).
eapply Y0c;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply Y0c;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(YNS _ _ Qb))|lia].
+eapply Y0c;[exact(paid_seq C _ _ _ _ _ _(YNS _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply Y0c;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- lazymatch type of Q with context[Ymaj ?key ?sh ?f ?args ?tail]=>destruct(Ymaj key sh f args tail)as[d|]eqn:Size end.
{ apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as<-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply Y0c;[refine(Ymak C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(YIK _ _ _ _ _ D Qa). }
apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkVP C _ _ _ _ _ _ _ _ _(YZr C prices rate root start YIK rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qw3.YkVT C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(YIK _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qei2.
Module Qei3.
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
Import QN QT QQ QaO QaP QJ Qbk QaT QkC QbY Qar QaEx Qh5 Qaz Qap Qab.
Open Scope N_scope.
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo.
Import QJ Qe7 Qap Qar QaO Qhz QaR Qpu Qc6.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import QcM QdJP.
Local Opaque evaluate Yi.
Lemma fresh_room {F}(s mid:state 64 F):mapped s ->YZ s ->evaluate(Qc4.fresh_tx_call,s)=(None,mid) ->room mid+row_bytes<=room s.
Proof.
intros M(h&fp&sp&Ptr&O)New.
destruct(Ydi s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVq in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVr en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVg fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
rewrite(Yvq mid h1(proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(Yvq s h(proj1 Ptr)ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.
Lemma Ymal {F} C root(start:state 64 F)p q a b flat:Ybv C root start p a ->Ybv 0 root start p flat ->Ybv C root start q b ->forall s,reached root start(Seq p q)s ->mapped s ->has_heap s -> (forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->Yd8 C s(Seq p q) (1+N.max a(flat+b-C*row_bytes)).
Proof.
intros P Flat Q s Re M H Grow r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
pose proof(proj1(Flat s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H None u j L ltac:(discriminate)J))as Cost.
pose proof(N.mul_le_mono_l _ _ C(Grow u eq_refl))as Space;rewrite N.mul_add_distr_l in Space.
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End Qei3.
Module Qei4.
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
Import Qau Qa8 QaP QaM Qcz QY QJ Qab QQ Qak Qxb Qiz Qaf.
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
Import Qic Qtu QC9 Qms QzX QF0 Qoy QNr QL1 QaW QfQ QAF Qp9 QOY Qt9 QSO QuD QY QkT.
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
Import QG QN QQ QaM Qp9 QcO Qak QJ Qab QV6 Qt9 QOY Qic Qtu QfQ Q7K Q45 QIg QCd QuD Qc4 QkT Qd3i Qd3h Qd3Z QSY QUJ QdC7 Qfa.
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
Import Q7v Q2P QK4 Qc3c QkT QUT Q6g QcvA QSY.
Import Qbs QFk QaP QdB QQ QG QN QJ Qaf QY QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM Qoy Qar Qak QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx Qc4 QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qcz Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP QcGA Qr0 Qaz Qap QaR.
Import QaX QaW Q4l QVe Qb11 Qic QUJ QdOe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY QdOj QdOk QdOi QdOn Qdh4 QcM QfH QdOm QdPD QkI Qgf QdL4 QdPE Qak QbY QG8 QdPQ QdSU QdVw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdVx QdWf.
Import QdWh Qw3 QdWp Qc6 QGF Qj6.
Import QdWr QduH Qdof QOH QdVZ QegR QegU.
Import QdbH Qeh1.
  Import QdjS Qdjm QdTr Qdk3 Qeh7 Qdk8 QdkB.
  Definition way_price loops c l p:=exit_price(YIC loops c)c(Ybp l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YIC Ybp.
Theorem way_table_ok loops c names:YhX root start c ->Yksc root start loops ->forall l m,Ycq C root start(Ybp l) ->way_table loops c l names=Some m ->Ycq C root start(Ybp m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YzH C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlK5 _ c(Ybp l)C root start(YS7 root start loops c E L)E R p n W).
Qed.
End Table.
Definition sign_tx:list(mlstring*N):=((strlit "state_restore",QdXZ.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y34)::check_list).
Lemma port_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. rewrite QdkF.decl_modexp;reflexivity. Qed.
Lemma band_modexp {F} root(start:state 64 F):Ybv band_tx_rate root start(Yh guestFn_pre_modexp)Qeh8.modexp_paid.
Proof.
intros s R M H;refine(YGi Qeh8.lean_rate band_tx_rate s _ _ _ _ M H(Qeh8.direct_exp root start s R M H));vm_compute;[discriminate|reflexivity].
Qed.
Definition pre_seed:list(mlstring*N):=(strlit "pre_modexp",Qeh8.modexp_paid)::((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",Qegy.capped_flat)]).
Import QcU QdkX.
Definition tail_tx:=(strlit "state_restore",QIb.YIj)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yi3 tail_tx) []Yjc with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yi3 tail_tx) []Yjc=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import QehB QdaY Qcd Qfv.
Definition early_rows:=Eval vm_compute in match way_table[] (Yi3 sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (Yi3 sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match Ylzi sign_tx early_rows with Some n=>n|None=>0 end.
Lemma launch_checked:Ylzi sign_tx early_rows=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match Ylzj prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:Ylzj prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.
Lemma tail_position:QehC.stop_at 6%nat creation_body=Yjc.
Proof. reflexivity. Qed.
Definition creation_quote:=QehC.prefix_quote 10%nat tail_fee(YIC[] (Yi3 sign_tx)) (Yi3 sign_tx) (Ybp depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yi3 sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yi3 sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import QdkW QdkX.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Ykqo p then true else Ykr6 p.
Definition live_fee(p:prog 64):=if warm_mark p then Qdjm.warm_price else if Ykqo p then Qdjm.slots_price else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YIC tx_loops(Yi3 sign_tx)) (Yi3 sign_tx) (Ybp pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yi3 sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YYm(row_price[] (Yi3 sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YE Y8o+(merge_base+0)+exit_fee).
Import Qehy.
Definition small_entry:=Eval vm_compute in 1+(YE Ybs+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import Qei2 Qei0.
Definition small_quote:=Qei2.surcharge band_tx_rate small_entry pre_plain(Yi3 sign_tx) (Ybp pre_rows).
Import Qei3 Qar.
Definition first_op:=Qc4.fresh_tx_call.
Definition later_op:=Ydn false.
Definition first_quote:=row_price[] (Yi3 sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YYm first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YYm(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 1724000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb band_tx_rate credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qei2.surcharge Yi3 YrP message_rows row_table way_table exit_price row_price row_quote YIC YeM tx_loops copy_price warm_price slots_price Yktw Yktx del_paid_price deep_quote.
Theorem both_local:Ymaf QG.entry_call start ->(forall x,reached QG.entry_call start Yaf x ->YZ x) ->List.Forall(Ya0 QG.entry_call start)YrP ->Ybv band_tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qegy.capped_flat ->row_counts start ->Yksc QG.entry_call start tx_loops ->YbY QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->YbY QG.entry_call start(Yh guestFn_state_restore)QdXZ.capped_restore_price -> (forall u,reached QG.entry_call start Yjc u ->YbY Yjc u(Yh guestFn_state_restore)QIb.YIj) -> (forall sys s,reached QG.entry_call start Yaf sys ->reached Yaf sys merge_program s ->Qb4.Ybr s merge_program Y34) -> (forall sys,reached QG.entry_call start Yaf sys ->Ybv band_tx_rate Yaf sys(Yh guestFn_run_frames)joint_frames_total) ->Ybv band_tx_rate QG.entry_call start YLJ del_paid_price ->forall x,reached QG.entry_call start Yaf x ->mapped x ->has_heap x ->cheap_destroys Yaf x -> (forall p,reached Yaf x QaH.preparation p ->YbY QaH.preparation p(Yh guestFn_state_restore)QIb.YIj) -> (forall s en,reached Yaf x Yce s ->reached Yce s(Yh guestFn_frame_start)en ->Yj en=Yj s ->QdaY.pairs_ok(Yh guestFn_frame_start)en) ->forall d,Ybv band_tx_rate Yaf x YcTE(low_builder+low_both*d) ->YbY Yaf x merge_program(merge_base+merge_byte*d) ->Yd8 credit_rate x Yaf(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx Destroy PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(Ya0 Yaf x)sign_tx).
{ apply List.Forall_cons;[refine(QdPQ.put_given _ _ _ _ _ _(Yku9 _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ Yku5(Yku9 _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Yku6 _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YlVp _ _ _ M Rx);apply YlVU;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YkuA _ _ _ _ Rx a). }
pose proof(YAO Yaf x sign_tx Gl)as E.
assert(Seed:Ycq band_tx_rate Yaf x(Ybp pre_seed))by exact(YkuF _ _ _ _ _ _ _ port_decl(band_modexp Yaf x) (YkuF _ _ _ _ _ _ _ Yl2j(Frames x Rx) (YkuF _ _ _[]_ _ _ YfuC(YhI _ _ _ _ _ _ _ Rx Rows) (YkuG _ _ _)))).
pose proof(way_table_ok band_tx_rate Yaf x[] (Yi3 sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:Ycq band_tx_rate Yaf x(Ybp depth_rows)).
{ refine(YzH band_tx_rate Yaf x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(Ylzp band_tx_rate sign_tx early_rows prep_fee launch_fee message_fee Yaf x(YJ _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc3 _ _ _ _ _(proj1 M) (reached_trans _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:Ybv band_tx_rate Yaf x Yjc tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ya0 Yjc u)tail_tx).
{ apply List.Forall_cons.
- refine(QdPQ.put_given _ _ _ _ _ _(Quick u(reached_trans _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YkuA _ _ _ _ Hit a). }
pose proof(YAO _ _ _ Special)as ET.
exact(YlK5 _ _ _ band_tx_rate Yjc u(YS7 _ _[]_ ET(List.Forall_nil _))ET(YkuG _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Ycq band_tx_rate Yaf x(Ybp create_rows)).
{ refine(YzH _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(QehC.prefix_ok 10%nat tail_fee _ _ _ band_tx_rate Yaf x(YS7 _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok band_tx_rate Yaf x[] (Yi3 sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ybv band_tx_rate Yaf x p(live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yku3 as(_&R2&R3&_);destruct Yku4 as(_&_&_&S4&S5&_).
pose proof(YAO QG.entry_call start YrP G)as Orig.
assert(Empty:Yksc QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc3 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(QdsJ.Ylig band_tx_rate start Loops s Rs). }
destruct(Ykqo p)eqn:Sl.
{ pose proof(Yc3 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(QdsJ.Ylih band_tx_rate start Loops s Rs). }
pose proof(Yc3 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl9l in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ybv band_tx_rate Yaf x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ybp pre_rows)400%nat band_tx_rate Yaf x(YS7 Yaf x tx_loops(Yi3 sign_tx)E(YkuD _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ybv band_tx_rate Yaf x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ybv band_tx_rate Yaf x short_exit exit_fee).
{ exact(Yksd band_tx_rate Yaf x[] (Yi3 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (YkuG _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ybv band_tx_rate Yaf x merge_exit(small_exit+merge_byte*d)).
{ eapply Y0c;[refine(paid_seq _ _ _ Y8o short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_base+merge_byte*d)0).
+intros ps body rt H;pose proof Yku6 as D;rewrite H in D;injection D as ->.
exact(YrG band_tx_rate Yaf x merge_program(merge_base+merge_byte*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,Y8o;lia. }
eapply Y0c;[refine(paid_seq _ _ _ Ybs merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof Yku7 as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YE Ybs+(low_builder+0)+small_exit)).
unfold Ybs,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ybv c Yaf x first_op first_cost).
{ intro c;exact(Yksd c Yaf x[] (Yi3 sign_tx) []first_op first_cost E(List.Forall_nil _) (YkuG _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ymaf Yaf x).
{ intros pp uu h rr;exact(Hot pp uu h(reached_trans _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qei2.surcharge_ok band_tx_rate small_entry pre_plain(Yi3 sign_tx) (Ybp pre_rows)Yaf x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ybv credit_rate Yaf x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YGi band_tx_rate credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(Ymal credit_rate Yaf x first_op later_op first_cost(later_cost+both_bytes*d)first_cost(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QdVZ.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",QdsI.transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yi3 YrP)both_iteration_rows YdI with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YYm(row_price[] (Yi3 YrP)both_iteration_rows YdI)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ya0 QG.entry_call start)YrP ->Ybv both_rate QG.entry_call start Yaf small_flat ->Ybv both_rate QG.entry_call start YdI both_iteration_flat.
Proof.
intros G P;refine(Yksd both_rate QG.entry_call start[] (Yi3 YrP)both_iteration_rows YdI both_iteration_flat(YAO _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(YkuF _ _ _ _ _ _ _ Yku8 P(YkuF _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(YkuG _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YGi QdsI.decode_rate both_rate _ _ _ _ _ Ms Hs(QdsI.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Print both_iteration_flat.
Print both_iteration_flat.
End Qei4.
Module Qei5.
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
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qcw Qdb Qkp QBs QZ QT Qag QU Qb12 Qb14 Qb1J Q8c Qan QcV Qc7 QaJ Qcr QaM QQ QaZ QJ Qa5 QY QN Qat Qau Qae Qa8 Qak Qiz QaA Qvo Qad.
Open Scope N_scope.
Import alignment.
Import QlD.
Local Opaque Yi guestAst evaluate.
Local Abbreviation lo:=(n2w 88:word 64).
Lemma Ymam {F}(s6 s7:state 64 F)mv tx ev n:Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->Ya s6(strlit "tx")tx ->w2n tx+208<=w2n mv ->w2n mv+176<dimword 64 ->Yl s6 tx 200=panSem.Word n ->evaluate(Yej2,s6)=(None,s7) ->Yl s7 mv 96=panSem.Word n.
Proof.
intros Lm Le Lt Below Fit Cell Run;rewrite call_branch_shape in Run.
change(m_chain Yej8)with(Seq(Y52 32(YMk 152))(Seq(Y52 88(YMk 192))(Seq(Y52 96(YMk 200))(m_chain(List.skipn 3 Yej8)))))in Run.
destruct(Ya2 _ _ _ _ Run)as(x1&R1&T1);destruct(Ya2 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya2 _ _ _ _ T2)as(x3&R3&T3).
assert(Lw:forall k(s:state 64 F)v,eval s(YMk k)=Some v ->exists w,v=ValWord w)by(intros k s v E;exact(Yg4 s _ v E)).
destruct(Yej7 s6 x1 32 _ mv R1 Lm(fun v E=>Lw 152 _ v E))as(w1&_&K1&_&_&L1&_).
destruct(Yej7 x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lm) (fun v E=>Lw 192 _ v E))as(w2&_&K2&_&_&L2&_).
destruct(Yej7 x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lm) (fun v E=>Lw 200 _ v E))as(w3&E3&_&P3&_&L3&_).
assert(Lx:locals x3=locals s6)by congruence.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yej8) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Yej8 List.skipn List.In]in In;unfold Ya in Le.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(Yg4 s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Lx,Le in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(YejA _ x3 s7 mv T3 ltac:(rewrite Lx;exact Lm)Wd)as(K&_).
unfold Yl in*;rewrite K,P3.
2:{ intros o e In E;cbn[Yej8 List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia. }
assert(T:Ya x2(strlit "tx")tx)by(unfold Ya;rewrite L2,L1;exact Lt).
pose proof(YmF x2 _ _ _(Ybg x2(strlit "tx")tx(n2w 200)T)E3)as Q.
assert(Far:forall o,o<=88 ->(tx+n2w 200)%w<>(mv+n2w o)%w)by(intros o O E;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia).
rewrite K2,K1 in Q by(apply Far;lia);rewrite Cell in Q;symmetry;exact Q.
Qed.
Lemma Yman {F}(s6 s7:state 64 F)mv ev:code s6=Yi ->Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->w2n mv+176<dimword 64 ->evaluate(YQs,s6)=(None,s7) ->Yl s7 mv 96=panSem.Word(n2w 0).
Proof.
intros C Lm Le Fit Run;rewrite creation_branch_shape in Run.
destruct(YejF _ _ _ _ _ s6 s7 Run)as(b1&ls1&rt1&v1&u1&last&En1&Ev1&Inner& ->).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in*.
destruct(YejF _ _ _ _ _ en last Inner)as(b2&ls2&rt2&v2&u2&last2&En2&Ev2&Tail& ->).
assert(Cen:code en=Yi)by(unfold en;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Ev1);exact C).
destruct(Yeiz en u2 _ b2 ls2 rt2 v2 Cen En2 Ev2)as(p&nb&_&_& -> &_).
set(en2:=set_var(strlit "ct")(ValWord p)(set_locals(locals en)u2))in*.
destruct(Ya2 _ _ _ _ Tail)as(y1&Ec&Es).
destruct(YbM _ _ _ _ _ Ec Logic.I)as(vs3&b3&ls3&rt3&v3&z3&_&_&_&_&Ey1).
assert(Lct:Ya y1(strlit "ct")p)by(subst y1;unfold Ya,en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lmy:Ya y1(strlit "m")mv)by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite Yhf by discriminate;unfold en;cbn[set_locals locals];rewrite Yhf by discriminate;exact Lm).
assert(Ley:Ya y1(strlit "empty")ev)by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite Yhf by discriminate;unfold en;cbn[set_locals locals];rewrite Yhf by discriminate;exact Le).
clearbody en en2;clear Ey1 Tail Ec.
change(Yl last2 mv 96=panSem.Word(n2w 0)).
change(m_chain Yej9)with(Seq(Y52 32(Var Local(strlit "ct")))(Seq(Y52 88(Var Local(strlit "empty")))(Seq(Y52 96(panLang.Const(n2w 0)))(m_chain(List.skipn 3 Yej9)))))in Es.
destruct(Ya2 _ _ _ _ Es)as(x1&R1&T1);destruct(Ya2 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya2 _ _ _ _ T2)as(x3&R3&T3).
unfold Ya in Lct,Ley,Lmy.
destruct(Yej7 y1 x1 32 _ mv R1 Lmy ltac:(intros v E;cbn[eval]in E;rewrite Lct in E;injection E as<-;eauto))as(w1&_&_&_&_&L1&_).
destruct(Yej7 x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;rewrite L1,Ley in E;injection E as<-;eauto))as(w2&_&_&_&_&L2&_).
destruct(Yej7 x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w3&E3&_&P3&_&L3&_).
cbn[eval]in E3;injection E3 as<-.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yej9) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v _ Ev;cbn[Yej9 List.skipn List.In]in In.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(Yg4 s _ v Ev)|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(YejA _ x3 last2 mv T3 ltac:(rewrite L3,L2,L1;exact Lmy)Wd)as(K&_).
unfold Yl;rewrite K,P3;[reflexivity|].
intros o e In E;cbn[Yej9 List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by lia;lia.
Qed.
Definition Ymao {F}(s:state 64 F)mv(dlen:word 64):=Yl s mv 96=panSem.Word(n2w 0) \/Yl s mv 96=panSem.Word dlen.
Theorem Ymap {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yn m h0 ->w2n h0<=w2n Yy ->Ylv bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YBQ s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab -> (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YMk 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) -> (forall u,reached YOs s5 YQs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejH m h0 bo arr pl rows n bs cells u(clock site)) -> (exists st pad,Yb6 s5 st pad YG) ->forall tx dlen,Ya s5(strlit "tx")tx ->w2n tx+208<=w2n mv ->Yl s5 tx 200=panSem.Word dlen ->caller_path YnP YcQ site YOs s5 ->Ya site(strlit "m")mv/\Ymao site mv dlen.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)tx dlen Tx5 TxLow Len5 R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Yeiz s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yn in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yab hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yn s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YJf;apply(Yedy bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yej6 k In)). }
assert(Ti6:YBQ s6(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yn in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(Ymf _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YMk 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb6 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
  destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(YejK s6(YMk 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Cell7:Ymao s7 mv dlen).
{ destruct(bool_decide(r=n2w 0));cbn[negb]in E7.
- change(evaluate(YQs,s6)=(None,s7))in E7.
left;exact(Yman s6 s7 mv hp5(proj1 M6)Lm6 Le6 ltac:(pose proof(w2n_lt tab);lia)E7).
- change(evaluate(Yej2,s6)=(None,s7))in E7;right.
refine(Ymam s6 s7 mv tx hp5 dlen Lm6 Le6 _ TxLow ltac:(pose proof(w2n_lt tab);lia)_ E7).
+unfold Ya;rewrite Lc6 by discriminate;exact Tx5.
+unfold Yl;rewrite Mem6;exact Len5. }
assert(Post:(r=n2w 0 ->Yl s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl s7 mv field=Yl s6 mv field) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\ FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\ FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\ (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\ exists H7 kv,Yn s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yy/\ memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\ (r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YQs,s6)=(None,s7))in E7.
assert(A6:reached YOs s5 Yej0 s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YOs s5 Yej1 s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YOs s5 YQs s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YejJ m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh Hs6 ltac:(exact(Ymf _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yej2,s6)=(None,s7))in E7.
destruct(YejE m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yn;rewrite G7;exact Hs6|split;[exact(Ymf _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YBQ s7(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yn in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
  destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Yej7 s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yyr in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YBQ s8(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yn in*;rewrite G8;exact Hs'|unfold Yn in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yyr by lia;lia]).
assert(Hh8:Yn s8 H7)by(unfold Yn;rewrite G8;exact Hh7).
  destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yn in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(YhM s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yej5 s8 _(mv+n2w 32)%w kv);[exact(Ybg s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yn s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yy/\Y0P s8 hp tab 20 24 a/\ forall b len,owns b len ->YoM b len tab(array_keys a)(array_nodes a)(array_order a)(Yc5 a)24/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YoM,YU.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,YcM kv 20 c ->exists b len,owns b len/\YC b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(Y0f(n2w 88)tab kv 20 Yeiq At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(Y0f tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yy)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(Yeix s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yn in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
pose proof(YI _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hh8 in Q;injection Q as<-.
apply YJf;apply(Yeeo m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YC;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Yedx bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
  destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Yej7 s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9 ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yyr in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Yej7 s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YEY bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yyr in A by lia;lia. }
pose proof(YejL _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
split;[unfold Ya;rewrite L11,L10,L9,L8;exact Lm7|].
unfold Ymao,Yl in*;assert(Off:w2n(mv+n2w 96)%w=w2n mv+96)by(apply Yyr;pose proof(w2n_lt tab);lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyr in E by(pose proof(w2n_lt tab);lia);lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 96)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);exact Cell7.
Qed.
Theorem Ymaq {F}(a:state 64 F)mv bo arr pl rows n bs cells site:mapped a ->Yn a mv ->w2n mv<=w2n Yy ->Ylv bo arr pl rows n bs cells a ->(exists c,cells c) -> (forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) -> (exists st pad,Yb6 a st pad YG) -> (exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) -> (exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) -> (forall sn s1 tab,reached Ykk a Yut sn ->child_run Yut sn YMn s1 ->Yn sn tab -> (exists base,FLOOKUP(globals s1)YEC=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\ (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YC lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YMk 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) -> (forall u,reached Ykk a YQs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YejH a mv bo arr pl rows n bs cells u(clock site)) ->forall tx dlen,Ya a(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+208<=w2n mv ->Yl a tx 200=panSem.Word dlen ->caller_path YnP YcQ site Ykk a ->Ya site(strlit "m")mv/\Ymao site mv dlen.
Proof.
intros Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA tx dlen Txa TxLo TxHi Len R.
pose proof(Yein a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YJf;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached Ykk a(DecCall(strlit "m")One(strlit "msg_new")[]Y13)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached Ykk a Y13(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yede(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Yee0 a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YI _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yab mv(n2w 176))).
{ pose proof(YejO mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yab mv(n2w 176))in*.
pose proof(YEY bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YJf;apply(Yedy bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(YejQ YejP Yut Ykk a sm site mv Path Qm Msm Lmm ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YEY bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yn sn tab)by(unfold Yn;rewrite Gsn;exact Hmid).
pose proof(YEY bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yn in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(YejR a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(Ymf _ _))ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yn in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite Yhf by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached Ykk a YMn s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(Yeir a mv bo arr pl rows n bs cells s1 tab stop site Ykk a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia) (Ymf _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(Yeiw a mv bo arr pl rows n bs cells s3 tab site Ykk a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
change(w2n YG)with 2701132496 in TxLo,G80.
assert(Off:w2n(tx+n2w 200)%w=w2n tx+200)by(apply Yyr;pose proof(w2n_lt mv);lia).
refine(Ymap a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ymf _ _)Atk Ti5 Gk Hp5 M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab _ _ _ tx dlen _ TxHi _ R5).
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YC;change(w2n lo)with 88;lia.
+intros u AtU Mem Send;apply(GA u(reached_trans _ _ _ _ _ _ Q5 AtU)).
*rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
*intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2).
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yai _ _ Cs Ykk a YOs s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yai _ _ Cp Ykk a YOs s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
+unfold Ya;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;rewrite La_s1 by discriminate;exact Txa.
+unfold Yl in*;rewrite(Mc5(tx+n2w 200)%w ltac:(lia)ltac:(lia)),(Mc3(tx+n2w 200)%w ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1(tx+n2w 200)%w ltac:(lia)),(Ksn(tx+n2w 200)%w ltac:(lia));exact(eq_trans(Low(tx+n2w 200)%w ltac:(lia))Len).
Qed.
End Qei5.
Module Qei6.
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
Import QN QT QY.
Open Scope N_scope.
Import Qet QHw QhR QU QaM Qak Qa5 QJ QAI.
Local Opaque evaluate Yi.
Import QaZ QaD Q7z QfA Q4J Qaa QQ Qaj Qba QWD QdjI Q0v Q1Y QZ Qn4 Q7D.
Import QRK.
Import QH8 Qav Qbp Qa7X QlD.
Local Definition Ymar(p:prog 64):=match p with Dec x _ _ _=>bool_decide(x=QWD.access_key)|_=>false end.
Local Definition any_call(f:funname):=existsb(fun g=>bool_decide(f=strlit g))["count_tokens_in_data";"u256_is_zero";"memeq"].
Local Definition Ymas:prog 64:=match Y78 with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Local Definition Ymat:exp 64:=match Y78 with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Local Example body_shape:Y78=Dec(strlit "data")One Ymat(Dec nkey One(Yw1 200)Ymas).
Proof. vm_compute;reflexivity. Qed.
Local Example tail_marked:Ymar YbAK=true/\Ymar Y78=false/\ Ymar(Dec nkey One(Yw1 200)Ymas)=false/\local_path_check nkey any_call Ymas=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example fees_closed:forallb(YaF Ymar any_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ymas YbAK Y78 Ymat.
Lemma Ymau {F}(s a:state 64 F)tx n:code s=Yi ->Ya s(strlit "tx")tx ->reached Y78 s YbAK a ->Ya a nkey n ->Yl s tx 200=panSem.Word n.
Proof.
intros C Tx R Nn;destruct tail_marked as(Mt&Mb&Mn&Check).
destruct(Ya5 _ _ _ _ R)as[(E&_)|(q&u&Edge&Rest)];[rewrite E in Mb;congruence|].
rewrite body_shape in Edge;inversion Edge;subst.
destruct(Ya5 _ _ _ _ Rest)as[(E&_)|(q&w&Edge2&Rest2)];[rewrite E in Mn;congruence|].
inversion Edge2;subst.
pose proof(Ybkn Ymar any_call nkey Ymas(set_var nkey val0(set_var(strlit "data")val s))fees_closed C Check _ _ Rest2 Mt)as Same.
lazymatch goal with H:eval _(Yw1 200)=Some _|- _=>rename H into Ev2 end.
unfold Ya in Nn;rewrite Same in Nn;cbn[set_var set_locals locals]in Nn;rewrite FLOOKUP_UPDATE in Nn.
destruct(decide _)as[_|Bad]in Nn;[|contradiction Bad;reflexivity];injection Nn as ->.
rewrite(YbA5 _ s)in Ev2;[exact(YbD5 s tx 200 n Tx Ev2)| |reflexivity|reflexivity].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Transparent Ymas YbAK Y78 Ymat.
Theorem Ymav {F} (s t:state 64 F)ret:forall tx,Ya s(strlit "tx")tx ->mapped s ->evaluate(Y78,s)=(Some(panSem.Return ret),t) ->exists ws n r v,Yl s tx 200=panSem.Word n/\YbAp s ws/\ (eval s(Yw1 0)=Some(ValWord(n2w 0)) ->ws=[]) /\ w2n n<=Yj3 1/\r<=12000/\ ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+YbAk ws)*16+(12000+r)))].
Proof.
intros tx Tx M E;destruct(YbBI _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(Yhd _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ma':mapped a)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
destruct(YbAs a z ret Ma' Seg)as(ws&q&fin&Receipt&Qpath&_&_&_&Tok).
pose proof(YbAt _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YbAp a widths/\ (eval a(Yw1 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge YbAe(n2w(YbAk widths))).
{ destruct(classical_dec(eval a(Yw1 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(YlTi a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws&Receipt&Chose&Tok).
destruct(YaE YbA0 YbA2 charge last ret eq_refl Work)as(mid&B&Tail).
destruct Prices as(Nn&_&Rec&_&Size&_&Cap&_).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaO.Ybf nkey YbA0 eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaO.Ybf recipient YbA0 eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid YbAe(n2w(YbAk ws)))by(unfold Ya;rewrite(QaO.Ybf YbAe YbA0 eq_refl _ _ _ B Logic.I);exact Tok).
destruct(YlTh mid _ ret n r ws Nmid Rmid Tmid Tail)as(v&Value).
assert(Fa:forall off,eval a(Yw1 off)=eval s(Yw1 off))by(apply YbA5;[exact TxA|exact Ma|exact(YbJ _ _ _ _ R)]).
exists ws,n,(w2n r),v;split;[exact(Ymau s a tx n(proj1 M)Tx R Nn)|].
split;[|split;[rewrite<-(Fa 0);exact Chose|auto]].
unfold YbAp in*;destruct Receipt as[(-> &Tag)|(p&k&Addr&Nrows&Rows)].
- left;rewrite<-Fa;auto.
- right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows.
Qed.
Definition Ymaw {F}(s:state 64 F)tx:=exists p count widths,Yl s tx 208=panSem.Word p/\Yl s tx 216=panSem.Word count/\list.LENGTH widths=w2n count/\slots widths<=92274688/\ stored_widths(memory s)p 0 widths.
Definition Ymax {F}(s:state 64 F)tx:=exists n,Yl s tx 200=panSem.Word n/\w2n n<=262144.
Theorem Ymay {F} (s t:state 64 F)tx ret:Ya s(strlit "tx")tx ->mapped s ->evaluate(YaoC,s)=(Some(panSem.Return ret),t) ->Ymaw s tx ->Ymax s tx.
Proof.
intros Tx M Run Listed;pose proof(proj1 M)as C.
destruct(YaMp _ _ _ C Run)as(gas&reg&fl&_&Val&_&_&Limit).
destruct(Yzj _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&val&z&endst&Args&L&R&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Y78,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YbA4 s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(Ymav child z val tx Local M Calc)as(ws&n&r&v&Cell&Receipt&Legacy&Data&Rec& ->).
exists n;split;[exact Cell|].
pose proof(YbAw _ _ Receipt)as Rows.
assert(Keys:slots ws<=92274688).
{ destruct Receipt as[(-> &_)|(q&m&Q&NumM&Cells)];[vm_compute;discriminate|].
destruct Listed as(p&count&widths&Base&Num&Len&Keys&Stored).
pose proof(YbD5 _ _ _ _ Local Q)as Bq.
pose proof(YbD5 _ _ _ _ Local NumM)as Bm.
change(Yl s tx 208=panSem.Word q)in Bq;change(Yl s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
assert(Same:widths=ws)by(eapply YbCN;[exact Cells|exact Stored|exact Len|intros;reflexivity]).
subst ws;exact Keys. }
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u&last&_&Slots&End).
apply YuE in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as<-;unfold YaMo in Val;injection Val as _<-.
change(Yj3 1)with 31104957929 in Data;change(Yj3 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec.
change(w2n(n2w((4*w2n n+YbAk ws)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold YbAk in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
Import QG QJ QQ Qoy QN QT Qac QY QU Qak QU6 Qcx Q8X QRK QaM QEm Qkp Qae Qaj ProtectedGlobal QdjL QdjM Qaa QaXS Q1Y.
Local Abbreviation price:= (Yfv "price").
Local Abbreviation charge:=(Yfv "intrinsic").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Theorem Ymaz {F}(start m p:state 64 F)tx:mapped start ->reached QG.entry_call start(Ydn false)m ->caller_path price Yf4 p(Ydn false)m ->Ya p(strlit "tx")tx ->Ymaw p tx ->Ymax p tx.
Proof.
intros M R Path Name Listed.
destruct YlTn as(First&Slots&Read).
destruct(Yw0 charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yyy _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfM _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact YaeZ).
pose proof(Ygp _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Ymaw,Ymax,Yl in*;rewrite Mem in*.
assert(No:price Yaey=false)by reflexivity.
unfold Yaey in No,Tail.
destruct(YRz _ _ _ _ _ _ _ _ _ No Tail)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some([(tx_key,One);(Y2L,One)],(YaoC,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)D L)as ->.
pose proof(YbA4 s _ _ _ _ _ _ _ Args D(proj1 Ms)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
exact(Ymay child z tx v Local Ms Calc Listed).
Qed.
Lemma Ymb0 {F}(p en:state 64 F)tx hp:Ycpt en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->Ymaw p tx/\(forall i,i<=216 ->Yl p tx i=Yl en tx i).
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yl p tx i=Yl en tx i).
{ intros i B;unfold Yl;apply Words;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split;[|exact Header].
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact K|]]]].
apply(YbCg(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qei6.
Module Qei7.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ Qae QaT Qau Qay Qas Qab QU QaP.
Import panLang.
Import Qaw QT QaJ.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 QU6.
Import extra.
Import SiteTracker QbL.
Import QIm.
Import QaA QcG2 Qpk QQK QcFo QbS QRK QHm QqP QU6 QG QJ QN QT QU QQ Qaw Qah Qai QaJ Qak QbY Qc4 Qae Qab Qoy Qiz Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ Qae.
Import QHm Qak Qoy Qc4 QaA Qai QbS QcG9 QcGL.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfv "price")Ye1(Ydn false)=Some Yf4/\ spine_slot Ye1(strlit "tx")(Ydn false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Import QcFz Qei6 QaXS.
Lemma Ymb1 {F}(s:state 64 F)tx hp:Ycpt s tx ->Yn s hp ->w2n tx+208<=w2n hp.
Proof.
intros(a&n&widths&_&_&_&_&_& (h&fp&sp&Ph&_&Above&_) &_)H.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-;lia.
Qed.
Theorem Ymb2 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzT iter) ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye1 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->exists decoded ts,Ya en(strlit "tx")decoded/\Yn en ts/\w2n decoded+208<=w2n ts/\Ycpt en decoded/\Ymax en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycm _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhn8 _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdI iter ->YzT iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YhlW start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Yw0(Yfv "price")Ye1 _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhn9 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
exists decoded,hp;split;[exact Named|split;[exact(proj1 Ap)|]].
destruct(Yhlw start en lower decoded M At Te Input Named)as(_&Pre&_);split;[exact(Ymb1 _ _ _ Pre(proj1 Ap))|split;[exact Pre|]].
assert(TpName:Ya p(strlit "tx")decoded).
{ destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_&Em).
unfold Ya;rewrite(Yyy _ _ _ _ _(strlit "tx")Head eq_refl),Em;exact Named. }
destruct(Ymb0 p en decoded hp Pre(proj1 Ap))as(Listed&Header).
{ intros a Lo Hi;apply PriceWords;[change(2701132496<=w2n bs)in Sponge;lia|right;lia|exact Hi]. }
destruct(Ymaz start m p decoded M Rm Head TpName Listed)as(n1&Cell&Small).
exists n1;split;[rewrite<-Header by lia;exact Cell|exact Small].
Qed.
End Qei7.
Module Qei8.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas Qaa QZ Qab QU Qad Qac QcX QaP.
Import panLang.
Import Qaw QT QaJ.
Import Q6C QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QXx QRK Qb2j QcF5 Qxb QHm QAF QAo Qb8 Qlu QR4 QlD Qb2U Qb2V Qb2L Qb34 Qb2t QcF6 Qb3I QcF9 QdB Qan QaT Qau Qay Qaa QcX QaP.
Import QqP QU6 QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ Qak QbY Qc4 Qcc QZ Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import Qb2t QcFD QR4 Qas Qcc Qan Qae QG QJ Qa5 QY QaJ Qai QU QN QT QQ Qah Qac QIm QlD Qb3I Qad QZ QcFV QcFW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas Qaa QZ Qab QU Qad Qac QcX QaP.
Import panLang.
Import Qaw QT QaJ.
Import Q6C QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QXx QRK Qb2j QcF5 Qxb QHm QAF QAo Qb8 Qlu QR4 QlD Qb2U Qb2V Qb2L Qb34 Qb2t QcF6 Qb3I QcF9 QdB Qan QaT Qau Qay Qaa QcX QaP.
Import QqP QU6 QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ Qak QbY Qc4 Qcc QZ Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import Qb2t QcFD QR4 Qas Qan Qae QG QJ Qa5 QY QaJ Qai QU QN QT QQ Qah Qac QIm QlD Qb3I Qad QZ QcFV QcFW Qiz Qcc.
Import words.
Import asm.
Import QT QN QJ QbY Qac QQ Qai Qc7 Qaa Qak QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QHm Qoy Qc4 Qa5 QaM Qak.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak QbY QaX QVe QY QaR Qab QaJ Qai Qlu Qxb Qiz Qcc Qpk QcFD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas Qaa QZ Qab QU Qad Qac QcX QaP.
Import panLang.
Import Qaw QT QaJ.
Import Q6C QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QXx QRK Qb2j QcF5 Qxb QHm QAF QAo Qb8 Qlu QR4 QlD Qb2U Qb2V Qb2L Qb34 Qb2t QcF6 Qb3I QcF9 QdB Qan QaT Qau Qay Qaa QcX QaP.
Import QqP QU6 QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ Qak QbY Qc4 Qcc QZ Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import Qb2t QcFD QR4 Qas Qan Qae QG QJ Qa5 QY QaJ Qai QU QN QT QQ Qah Qac QIm QlD Qb3I Qad QZ QcFV QcFW Qiz Qcc.
Import words.
Import asm.
Import QT QN QJ QbY Qac QQ Qai Qc7 Qaa Qak QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QHm Qoy Qc4 Qa5 QaM Qak.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ QaX QVe QY QaR Qab QaJ Qxb Qiz QcGA Qr0 QlD Qlu.
Import Qak Qoy Qcc Qc4 Qai QcFD.
Import Qpk QQK QbY QcGN QcGP QcGO QXx Qb3W QcGQ QcGW QcF9 QcGf.
Import Qb2M Qb2e Qb3I Qb2g Qb2V Q6C QU6 Qei5.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition Ymb3 {F}(e:state 64 F):=exists tx ts n,Ya e(strlit "tx")tx/\Yn e ts/\ w2n YG<=w2n tx/\w2n tx+208<=w2n ts/\Yl e tx 200=panSem.Word n/\w2n n<=262144.
  Definition Ymb4 {F}(s:state 64 F):=exists msg,Ya s(strlit "m")msg/\ exists n,Yl s msg 96=panSem.Word n/\w2n n<=262144.
Theorem YaWd input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylv bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye1 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykk a Yen e ->caller_path Ymc Ykk a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVp e) ->forall pre m site,reached QG.entry_call start Yaf pre ->inv pre ->Yl pre bo 24=Yl first bo 24/\YpL pre bs bo arr ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path YnP YcQ site(Ydn false)m ->lower<=clock site ->inv m ->YeYP bo arr pl rows n bs cells m -> (forall e,caller_path Ye1 Yen e(Ydn false)m ->lower<=clock e ->Ymb3 e) ->Ymb4 site.
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YAa input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yn4 input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables Data.
assert(Mid:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YeiS start pre m lower bs pl rows n bo arr c M(Yac _ _ _ D)U P ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yo;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path Ye1 Yen e(Ydn false)m ->lower<=clock e ->caller_path Ymc Ykk a Yen e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykk a YQs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,YekB u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(Yhkz input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yyy _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yelh start e a u bs pl rows n bo arr tx log buf key mv _ M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YelS u tx key _ Hit)]. }
assert(InvE:forall e,caller_path Ye1 Yen e(Ydn false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(Yhky input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
destruct(Yw0 Ymc YnP _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(Yw0 Ye1 Ymc _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(Yay _ _ _ _ Ras)as Ta;pose proof(Yay _ _ _ _ Rea)as Te.
pose proof(InvE e ToE ltac:(lia))as Ie.
assert(Fl:Yejt e bs(w2n YG)).
{ pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(YhkJ e bs pl rows n bo arr c Cat row tab Member RowSlot);lia. }
assert(Bs:w2n bs<=w2n bo)by lia.
pose proof(Yac _ _ _ D)as B.
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(Yejz start e a bo arr pl rows n bs cells M B Cells AtE EtoA Sponge Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&OrdA).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeYH start m lower M B U P Mid ltac:(pose proof(Yay _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm pre m e a mv At Initial Fresh ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit)as(((nk&Nk&Bound) &RowsA) &Recipient).
assert(NkVal:w2n(n2w nk:word 64)=nk)by(rewrite w2n_n2w;apply N.mod_small;change(nk<18446744073709551616);lia).
destruct(Yejc m a h mv(n2w nk)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(Ybxe start e Yen M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
destruct(Data e ToE ltac:(lia))as(tx&ts&dlen&NameE&Hts&FloorTx&RoomTx&Cell&Small).
unfold Yn in Hts,He;rewrite He in Hts;injection Hts as<-.
pose proof(OrdA eh He)as Oh.
assert(TxA:Ya a(strlit "tx")tx)by(unfold Ya;rewrite(Yyy _ _ _ _ _(strlit "tx")EtoA eq_refl);exact NameE).
assert(CellA:Yl a tx 200=panSem.Word dlen).
{ unfold Yl in*;rewrite(Yekj e a eh _ _(tx+n2w 200)%w Me He Le(Yejy start e M B AtE)EtoA);[exact Cell| |];rewrite Yo by(pose proof(w2n_lt eh);lia);lia. }
destruct(Ymaq a mv bo arr pl rows n bs cells site Ma Ha Limit Ia Cells Sp ltac:(exists Yc1,Yc0;exact Lay)KS KK)with(tx:=tx)(dlen:=dlen)as(Named&Short).
- intros sn s1 tab Q Cr Hp.
destruct(Yekd start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L0&R0).
split;[exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L0;lia|exact R0]]|].
split;[exact(RowsA sn s1 tab Q Cr Hp)|].
exact(YemK start e a sn s1 mv tab M B AtE EtoA Ha Limit OrdA Recipient Q Cr Hp).
- intros u R Send MemKeep.
destruct(Hits e a u mv ToE ltac:(lia)EtoA Ha OrdA R Send MemKeep)as(key&Name1&Pair).
exact(YekH a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name1(Pair _)).
- exact TxA.
- exact FloorTx.
- lia.
- exact CellA.
- exact After.
- exists mv;split;[exact Named|destruct Short as[Z|Z]].
+exists(n2w 0);split;[exact Z|change(0<=262144);lia].
+exists dlen;split;[exact Z|exact Small].
Qed.
Theorem Ymb5 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylv bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzT iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye1 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykk a Yen e ->caller_path Ymc Ykk a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVp e) ->forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->forall entered fresh,reached QG.entry_call start Yaf entered ->evaluate(Qc4.fresh_tx_call,entered)=(None,fresh) ->caller_path YnP YcQ sc(Ydn false)fresh ->Ymb4 sc.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
intros en mid Ren Fresh Path.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yevm start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUt start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
apply(YaWd input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables).
intros e PathE TimeE.
assert(Body1:forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v)by(intros u v r Ru Ev Tv Gu;exact(Body u v r Ru Ev ltac:(lia)Gu)).
assert(Inp:forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzT iter)by(intros iter T R;exact(proj1(Spans iter T R))).
destruct(Qei7.Ymb2 input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(tx&hp&Nm&Hen&Room&_& (dlen&Cell&Small)).
destruct(QdjP.YlTr input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_&_&_&_&tx1&hp1&Nm1&NmE&Hen1&Ts&Keep& ((LocE&_) &_) &Lo&_).
unfold Ya in Nm,Nm1;rewrite Nm in Nm1;injection Nm1 as<-.
unfold Yn in Hen,Hen1;rewrite Hen in Hen1;injection Hen1 as<-.
assert(Rm:reached QG.entry_call start(Ydn false)mid)by(eapply reached_child;[exact Ren|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ PathE))as AtE.
destruct(YhnT input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init Body1 Spans Mf Seed Low Sponge BsBo BoArr Code en mid e Ren Fresh PathE TimeE)as(_& (tx2&r2&eh&Nm2&_&_&He&Hr&_) &_).
unfold Ya in NmE,Nm2;rewrite NmE in Nm2;injection Nm2 as<-.
exists tx,eh,dlen;split;[exact NmE|split;[exact He|split;[exact Lo|split;[exact(Qei7.Ymb1 _ _ _ LocE He)|split;[|exact Small]]]]].
unfold Yl in*;rewrite Keep;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qei8.
Module Qei9.
  Import Qc3d.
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
Import QT Qag Qan QaJ QQ Qac QJ QY QN Qak Qiz.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaJ Qan Qay Qby QaD QgV QmJ Qb8 QbY QdW Qa7 Qcg QdG QeW Qiz Qp9 QXx Q2a Qpk QHn QTW Qk7 Qre QR3 QwX QHL Qt9 QFA QcHp Q2L QcHq Q9x QHG QcHv QLJ QcCj QbXy QcCW Qa5 QcI2 QkT.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QaM Qoy Qei8.
Theorem Ymb6 input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhqw eligible start(lower+1) ->forall sc,reached QG.entry_call start YcQ sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yaf entered ->evaluate(Qc4.fresh_tx_call,entered)=(None,fresh) ->caller_path YnP YcQ sc(Ydn false)fresh ->Ymb4 sc.
Proof.
intros Eligible D start U P Res sc Site Time entered fresh Renter Fresh0 Path0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(YhqP input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YeiN input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YeiQ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9A input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhna input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yevp input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygx b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPw b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh89 start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXZ start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YYg input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yai _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yai _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydx Yo6=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjV,b)=(None,bret) ->lower+1<=clock bret -> (Ygx b bo arr pl rows n bs ws b/\YkC b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws bret/\YkC bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4U input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylt b Yju h ->evaluate(YgI,h)=(None,hret) ->lower+1<=clock hret -> (Ygx b bo arr pl rows n bs ws h/\YkC h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws hret/\YkC hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yju h YgI h).
{ change(reached(Seq YgI YhV)h YgI h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4U input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yet YfC)init ->lower+1<=clock init ->Ygx b bo arr pl rows n bs ws init/\YkC init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhqf input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yew4 b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init/\YkC init bs bo)by(intros init R;pose proof(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:YhqQ start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfo start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yaf x ->lower+1<=clock x ->Ygx b bo arr pl rows n bs ws x/\YkC x bs bo).
{ intros x Rx Tx.
exact(Yew3 start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygx b bo arr pl rows n bs ws u ->Ygx b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:YewB start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yaf pre ->lower+1+1<=clock pre ->Ylv bo arr pl rows n bs(fun c=>c=ws)pre ->YkC pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(YhqU input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(Ymb5 input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time entered fresh Renter Fresh0 Path0).
Qed.
Theorem Ymb7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhg start(lower+1) ->forall sc,reached QG.entry_call start YcQ sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yaf entered ->evaluate(Qc4.fresh_tx_call,entered)=(None,fresh) ->caller_path YnP YcQ sc(Ydn false)fresh ->Ymb4 sc.
Proof.
intros D start U P Res.
refine(Ymb6 input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRk input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPD Yk7 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhgZ input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>YhgF Yk7 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qei9.
Module QeiA.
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
Import QZ QT Qag QcQ Qcf Qd5 QjT QiS Qjf QaG Qah Qn3 QmG Qol QQ QbM QaH Qac Qai Qm3 Qjz QdC Qnr Qjr Qaf Qfa QJ Qab Qcd QY QN QG QjX Qnw Qis Qi0 Qiu QcT8 QcT7 QbBj QbBq QbWc.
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
Import QCT Qxj Qbes QEk Qbeu Qas QT Qag Qcf QiS Qao Qjf QaG Qah QQ Qac QdK Qjz QdC Qaf Qaq QJ Qaj Qfp Qs5 Qpf Q1c QY QN QG QjX Qlf QjE Qau QNq QcaD QaV QcF.
Import byte.
Import QFW Qaj QlN QD5 Qqd Qq5 QaV QpN Qdu Qbc QdK QdC Qlf QjE Qau QG7 QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QcQ QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QIV QD4 QIQ QKZ Qao Qbj QaG Qah QQ Qac QxL Qai QJ Qab QzS QY QN QG Qae Qba Qad QFH QGf QKz QJM Qag Qcf QcF Qxj QDr Qaf Qaq QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT Qjr QbM.
Import QKO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdC Qaf QN QBw Qa2j QdaY QjX Qjz QacV Qbc Qaj Qiu QVH QWR Qhx Q4A Q2U Qas QSX QXN QfG QcF QVh Qag Qaq QEP QJ QT6 QGy QwE QQR Qcd QcO QWq Qb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qbj QaG Qah QQ QaH QfG QyC Qac Qai QJ QaV Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qae Qbs Qba QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QdC QX6 Qao.
Import alignment.
Import QcvO Q2V QQR Qad QwE QL9 Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qaf QjX QdK Qcvv QcvP Qfa.
Import Qcvy Qcvz QjB QcPg QfY QcTj QJ5 QRs Qa3 QlH.
Import Qau QYg QcwY QcwZ Qcwa Qcx7 QcvA QSJ Qcvw QaX QaV QY7 Qnq Qic QkT.
Import ffi.
Import List.
Import QcI3 Qas QaX QdC Qab Qcd QcIH QcIJ Qjr QG7 Qau QcIS Qba Qbj Qbc Qdu QWM Qao Qd5 QZ Qag Qaf Qac QQ QG QN QT QaG Qah QY Qai QbM QaH QfG Qfa QxB QJ Qaq Qacu Qaj Qfv Qae.
Import Parameters SourceSemantics.
Import QkT QSJ QY7 QcxU QcxS Qic QGy QcI3 QcIS QcyU QcyW QZ QT Qd5 Qao Qai QdC Qnr Qaf QJ Qab Qcd QN QG Qis Qi0 QiS Qjf Qfa QQ Qah Qac Qaq QjX Qjr QmG Qjz QcQ.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QdK Qaf Qaq QJ QY QN QG QZ Qao QaG QdC Qjz QcF QcQ Qaj.
Import Parameters.
Import extra.
Import Qab Qbj Qi0 Q1K Q33 QZT QcF QY QxB QF5 Qag QaG Qa6 QcQ QcyZ QcIS Qfa QkT QcyW Qcya QcO QAm QUJ Qic Qcz7.
Import panLang.
Import QjX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw QaG SiteTracker QbM QY Qw5.
Import QwY QU1 QQa Qag Qcf QhS Q3c QZ QT Qd5 Qao Qai QdC Qnr Qaf QJ Qab Qcd QN QG Qis Qi0 QiS Qjf Qfa QQ Qah Qac Qaq QjX Qjr QmG Qjz QcQ.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QdK Qaf Qaq QJ QY QN QG QZ Qao QaG QdC Qjz QcF QcQ Qaj.
Import Parameters.
Import extra.
Import Qbj Qfa Q1K Q33 QZT QcF QxB QF5 Qa6.
Import QdK QbE5 QbB1 QbAy QAT Qd5 Qi0 QpC Qis QbB0 Qai Qcd QcQ Qab QbM.
Import QiS SiteTracker.
Import Q3c Q1c Qjf Qjz QaG QQ QaV Qdu Qaj QdC QG QJ Qaf QN QT Qaq QY QU1 Qao Qag Qjr QZ Q9d Qm3 QbQg QQa.
Import list.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qag Qao QG QJ Qaq Qaf QN QT QY Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qis Qjf QG7 Qau Qas QcO Qcb0 QYr QcaE Q1c QjX Qcf Qbs Qae Qad Qb2 QcT7 QcT8.
Import HostMemory.
Import alignment.
Import Qcz9 QWq QdaZ Q3c Q1c QG7 QcT8 QcT7 QacV Qbc QNq QcaD QaV QYr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Theorem Ymb8(Reg:T->Prop) (p z x:T)r lower site args: (forall a b,mapped a ->YlS a b ->Reg a ->Reg b) ->mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->lower<=clock z ->YVd Reg p lower(strlit "move_ether") ->YVd Reg p lower(strlit "emit_transfer_log") ->reached prologue p site x ->YN site(strlit "run_precompile")args ->Reg x.
Proof.
intros Frame Mp Init Run Time Move Emit At Here.
set(Tracked:=YigW Reg).
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkhB as(Closed&Prefix).
set(Inv:=fun s:T=>forall v,Yx v=Yx s ->memaddrs v=memaddrs p ->be v=be p ->Tracked v).
assert(End:Inv x).
{ refine(QacV.reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue p Inv _ _ _ Closed prologue Prefix p site x(proj1 Mp)(reached_root _ _)_ At Mark).
- intros s t Same Prior v Eq Dom Byte;exact(Prior v(eq_trans Eq Same)Dom Byte).
- intros q Pure u o t Now Prior RunQ _ v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
exact(YdD _(@Yb3 HostMemory.HostMemory 3)q Pure u t o(YJ _ _(proj1 Mp)_ _ Now)RunQ).
- intros q f args0 Ok Called u b ls rt o t Now Prior Enter RunQ Flow.
pose proof(path_mapped _ _ _ _ Mp Now)as Mu.
pose proof(YbD _ _ _ _ _ _ _ _ _ Now Called Enter)as Visit.
destruct(evaluate_invariants _ _ _ _ RunQ)as(Dom1&_&Byte1&_).
pose proof(YbJ _ _ _ _ Visit)as Dom0;pose proof(reached_byte_order _ _ _ _ Visit)as Byte0.
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+intros v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
destruct Enter as(vs&Args&Look&Tick);pose proof(proj1 Mu)as Cu;rewrite Cu in Look.
exact(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t o Cu RunQ).
+apply bool_decide_spec in M;subst f.
pose proof(YaP _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(YigY Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Move q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(YigZ Reg t v);[|exact(YigX Reg t(YI _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
+apply bool_decide_spec in M;subst f.
pose proof(YaP _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(YigY Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Emit q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(YigZ Reg t v);[|exact(YigX Reg t(YI _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
- intros v Eq Dom Byte;apply(YigZ Reg p v);[|exact(YigX Reg p Mp Init)].
split;[exact(f_equal snd Eq)|split;[exact Dom|split;[exact Byte|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]]. }
exact(YigY Reg Frame x(End x eq_refl(YbJ _ _ _ _ At) (reached_byte_order _ _ _ _ At))).
Qed.
  Theorem Ymb9 input ctxt s0 k cut(x en fin:T)r ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(clock(x)) ->cut+1<=clock x ->2<=clock x ->YjRL start(clock x-1) ->reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->YqB x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->cut<=clock fin ->Yl en ev 112=Word msg ->~YiQ en msg ->YfuD en.
Proof.
intros D start U P Setters Cut Two(Systems&Txs&Res&Au)Origin Visit Frame Root Fr Floor Gap Run Time Ptr Busy.
assert(E:exists low,clock x=low+1+1)by(exists(clock x-2);lia).
destruct E as(low&E).
assert(E1:clock x-1=low+1)by lia.
rewrite E1 in Systems,Txs,Res,Au;rewrite E in Setters.
assert(U0:YB QG.entry_call start(low+1))by(intros q a f args b ls sh C S A E0 B;exact(U q a f args b ls sh C S A E0 ltac:(lia))).
assert(P0:YA QG.entry_call start(low+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Index:YhrW en msg).
{ refine(YjRK input ctxt s0 k low x en ev rec msg D U0 P0 Systems Txs Res Setters Au ltac:(lia)Origin Visit Frame Root Fr Floor Gap Ptr Busy). }
assert(Ev:YF en ev)by(change(YF(Yj en)ev);rewrite Frame;exact(proj1 Root)).
exact(YjQw input ctxt s0 k cut en r fin ev msg D U P Visit Run Time Ev Fr Ptr(YhrX input ctxt s0 k en msg D Visit Index)).
Qed.
Theorem YmbA input ctxt s0 k cut x en r fin ev rec(Reg:T->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin -> (forall m,Yl en ev 112=panSem.Word m ->~YiQ en m ->YfuD en) -> (forall s,Reg s ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall s t hp top,mapped s ->table_heap_frame s t hp top -> (forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->YVd Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run NoErr TimeFin Raw Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&_).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQ4 input ctxt s0 k x cut D U P(YiC _ _ Setters) (proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YJ _ _ C0 _ _ Site).
destruct(YiQ6 input ctxt s0 k x cut D U P(YiC _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YwQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhw en ev(rec+n2w 16)%w).
{ apply(Yuy x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(YdyH start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yl en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->YxF en cell).
{ intros cell Later.
destruct(classic(YiQ en msg))as[Quiet|Busy].
{ destruct(YazN en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(YhrT en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yeq(w2n w)(globals en) ->YxF en w).
{ exact(Raw msg eq_refl Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:Yhw caller ev(rec+n2w 16)%w).
{ apply(Yuy en caller ev _ Fr FreshEn).
intros w Later.
refine(YYX input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YJ _ _ Ce _ _ Hit)as C.
assert(A:YF caller ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcN caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yiha input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
  Theorem YmbB input ctxt s0 k cut x en r fin ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yh7 start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin ->Yl en ev 112=panSem.Word msg ->(~YiQ en msg ->YfuD en) ->forall a,w2n ev<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P Setters Auth Time At Evx Curx Site Frame Run NoErr TimeFin Ptr Above a High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
destruct(YiQ4 input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(YiQ6 input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YwQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhw en ev(rec+n2w 16)%w).
{ apply(Yuy x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(YdyH start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Slot:memaddrs en(ev+n2w 112)%w).
{ exact(QKz.Yfzh en ev Men Fr 112 ltac:(lia)eq_refl). }
assert(Move:forall w,w2n rec+16<=w2n w ->YxF en w).
{ intros w Hw;destruct(classic(YiQ en msg))as[Quiet|Busy].
- intros site caller args b ls rt Ac Call _;exfalso.
exact(YhrT en caller site args ev msg(proj1 Men)Even Slot Ptr(proj2(YazN en fin ev msg r Even Ptr Run NoErr))Quiet Ac Call).
- refine(Above Busy w ltac:(lia)_).
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
assert(Emit:forall site y args,reached prologue en site y ->YN site(strlit "emit_transfer_log")args ->Yhw y ev(rec+n2w 16)%w).
{ intros site y args Ay Call;apply(Yuy en y _ _ Fr FreshEn);intros w Later;rewrite Tag in Later.
refine(YYX input ctxt s0 k en y site w cut D Site _ _ Ay(ex_intro _ args Call)).
- rewrite Run;exact TimeFin.
- intros p u args0 b ls rt r0 z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r0 z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter RunC FlowC;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t RunC FlowC).
- exact(YfRX input ctxt s0 k en site caller args b ls rt ev(rec+n2w 16)%w a D C0 Site Even Fr ltac:(lia)High Emit Ac Call Enter o t RunC FlowC).
Qed.
End QeiA.
Module QeiB.
  Import Qhz QtJ Qoa QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL Qdy.
Import Qa5.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD Qdy QcT0 Qac Qa3 QcE Qb7 Qaw Qa5 Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import Qcy4 QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdsM QcL Qdk QeT QcK Qb7 QcE QbS Qei8 Qei9 Q2a Q7Q Q4l Qdy.
Theorem YmbC:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yaf en ->reached Yaf en YcQ site ->1<=clock site ->Ymb4 site).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&_)start en site Top Path Time.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Top))Path eq_refl)as Way.
rewrite Yh84 in Way.
destruct(Y3i _ _ _ _ _ _ Way Yh85)as(mid&Ev&R).
refine(Ymb7 input ctxt s0 k 0 D U1 P1 Res site(reached_trans _ _ _ _ _ _ Top Path)_ en mid Top Ev _).
- lia.
- exact(Yh83 YQc YnP _ _ _ _ R Yh86 Yh88).
Qed.
End QeiB.
Module QeiC.
Import Qhz QtJ QbH QCk Qoa QcU QY.
Import QaJ QwG.
Import Qbx QGe QaK Qao Qac Qan Qai QaT Qah Qaw QqK Qx1 QdV Qxj Qb2 Qag QbU QTX QaX QaM QQ QjV Qgq Qpl Qbv QJ QN Qae Qbs Qba Qad Qul QDX QZ3 Qb3R QSj QUj QcH0 Qab Qdv QaE QbR9 Qaj QcHU QPT Qaa QZ QU.
Import panSem.
Import QBa Qaw Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qhj Qat Qas QaC QbU.
Import SourceSemantics.
Import Qai Qd3 Qan QY QU Qad.
Import panProps.
Import QFk Qah Qkf QOF QUp.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QgL QSS Qbkz Qbfg QdA Qez Qas QT QU Qan Qah QQ QbM Qai QJ Qab Qaj QcR6 Qmq Qfp Qpf QnN QY QN Qat QG QcTV Qag Qbg QaW Qaf Qlf QjE Qau Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QcU QdV QaX QZ Qa3 Qa6 Qgq Qad Qaj Qaa Qbb QQ Qbv QbL.
Import Parameters.
Import lemmas.
Import Qpl QjV Qba Qul Qaa QwG Qx1 QgF Qcb Qco8 Qco7 Qya Qagk QDh Qkq QR3 Qco9 QAA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64), (Ybd start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YDo mid bs tx log msg fence first(Yaj base packet stop) /\ YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yaj base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yemw s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(Yhnl s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbF in*;now rewrite Gl|].
split;[apply(Yhng s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yl in*;now rewrite Mem|].
split;[apply(YI9 s t msg);[unfold Yl;now rewrite Mem|exact Loc]|].
exact(Yg3d s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->Yfu Yim Y36 Yv3 p=false ->reached QG.entry_call start p en ->YgO start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=YoX(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yim creation_child_mark before_creation)(functions guestAst)=true/\ Yfu Yim creation_child_mark before_creation QG.entry_call=true/\ Yfu Yim creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->YgO start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YEt deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 96)%w=memory caller(msg+n2w 96)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yj1I start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YJ _ _ C _ _ W)as Cw.
pose proof(Yay _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(Ybe3 _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YJC start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yl w msg 24=Word ptr)by(unfold Yl;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj1H w caller msg ptr Cw Mw(Y2s u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:YpK u msg).
{ apply(YbeJ start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y2s u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YMQ w caller YdR hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YBi key(Reflected key In)w caller YdR hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yl u msg 24=Word(n2w 0)).
{ pose proof(Yj1J w caller msg Cw Mw RegionW Path)as Z;unfold Yl in*;now rewrite<-Mem. }
assert(Zero:Yl caller msg 24=Word(n2w 0)).
{ unfold Yl in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y9q u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd3 caller bs tx msg fence first(Yaj base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdUV start w C W)as(d&Init&From).
pose proof(YJ _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yai _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yai _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiRX input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 96)%w=w2n msg+96)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:YgO start deploy x).
{ destruct(range_below_output start w Ybe C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(Yhnk u caller(locals u)target bs tx msg fence first hp stop base(YJ _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yemv u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(Yhno u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(Yhnp u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg3d u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj1N input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 96)%w)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YC;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhnb caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia) (Ygz caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YEt deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeW _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call v)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qcf.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YEt p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 96)%w=memory s(m+n2w 96)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(YoX(strlit "process_message"))Yfp s creation_body en ->lower<=clock s ->memory s(m+n2w 96)%w=memory en(m+n2w 96)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qcf.entry_body s _ _ _ _ _(YJ _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbeL start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(Ybe3 _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbJ _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YJ _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbJ _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 96)%w=w2n m+96)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj1P input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 96)%w)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YC;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End QeiC.
Module QeiD.
Import Qaa Q4s.
Import Qhz QtJ Qba QeE QbH Qgq QGe QCk Qoa QcU QY.
Import QwG Qbx QFY Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QcU QdV QaX QZ Qa3 Qa6 Qgq Qbb QQ Qbv QbL Qpl QjV Qba Q4s Qaa QwG Qco0.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH Qba Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QwG QzD QFY Qbx QdV QcT0 Qac Qa3 Qbv Qa5 QU QHz Qfa QcoA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import QA1 Qcy4 QwG Qco0 Qgq QaX.
Local Opaque evaluate Yi guestAst.
Import QJc QdsL QeiC.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yaf sys).
Hypothesis Sources:YbeL start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->YZi s ptr.
Proof. intros T R N;exact(proj1(Yj18 start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPa _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yaf sys YhK wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Yl s msg 96=Yl wrapper base 96.
Lemma route_low s ptr:lower<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(Ylil _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")msg ->YZi s msg/\low s msg) ->reached Yaf sys(YrQ(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_no])YhK entry(YrQ(strlit "process_message"))last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVP entry u p C Prefix)as(Slot& ->);apply YbSe in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpK entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q entry u _ msg C Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Yl in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yaf sys YhK s ->Ya s(strlit "msg")m ->YZi s m) ->reached Yaf sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yaf sys YhK en/\Ya en(strlit "msg")msg/\Yl last msg 96=Yl en msg 96.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPa _ _ Top _ _ At0)as At.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypo++[seq_first;conditional_yes;binding_tail;seq_second])YhK en creation_call last)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by(exact(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Prefix))).
rewrite(proj2 YrZ)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrZ)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKN c)in Bind.
change(child_run YKN c creation_call z)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ b c YbWR(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKN in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCU Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpK en msg)by(exists hp,fp,sp;auto).
pose proof(Yd6Q en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yl;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yaf sys Yfp s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yaf sys creation_body en/\Ya en(strlit "msg")msg/\Yl s msg 96=Yl en msg 96.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl2Q start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPa _ _ Top _ _ R0)as R.
pose proof(YOB _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ym5 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtA _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1V _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yl;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yaf sys Yco s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl2R start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yl en msg 96=Yl v msg 96)by(unfold Yl;now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Yl in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QeiD.
Module QeiE.
  Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QG Qak QQ Qgy QaX Qa5.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qaw QZ Qhf QaJ QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ QdV Qfv QfG Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QwG Qyf QhS Qa3 Qa6 Qgq Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qau Qbs QN QT QJ QU QG QQ QaX QaT Qaw Qab QbL QsJ QdV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QsJ QN QT QJ QU QG QQ QaT Qaw Qab QaJ QNp Qb0x Qms Qxj Qgq QdV QaX Qa5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import panLang.
Import Qaf QU QhS QbL QaM Qa5 QdV QaJ QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Import asm.
Import QU QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb7 QhS QaH.
Import QbL.
Import Qgq.
Import Qbs QN QT QJ Qaf QU QG QQ QaX Qa5 QaT Qaw QZ QaJ Qab Qau QsJ QdV Qfv QfG Qas.
Import ffi.
Import QaX QaT Qaw QZ.
Import Qab Qau.
Import QLe QNp.
Import QQ Qas.
Import QaH Qak QhS QbL QaM Qa5 QdV QN QT QJ Qaf QU QG Qb0z QcCk QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import QU Qaf.
Import Parameters.
Import QaX Qa5.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv.
Import extra.
Import option.
Import list.
Import Qgq.
Import QZ QfG.
Import QdV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt8 QqP QG QQ Qaw QU Qab QZ Qiz Qas Qa5 QN QT QdV QaX Qj5 QJ Qaf.
Import Qhz QtJ Qgq Qoa.
Import QaJ QwG.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QdV QaX QZ Qa3 Qa6 Qgq Qbb QQ QbL QwG.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QdV QcT0 Qa3 Qyf QcE Qb7 Qaw Qa5 QU QHz Qfa QcoA QAA QcT4 QcoB Qcy4 QaX QY7 QJc.
Import Qhz QtJ Qgq Qoa.
Import QaJ QwG.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QdV QaX QZ Qa3 Qa6 Qgq Qbb QQ QbL QwG.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QdV QcT0 Qa3 Qyf Qaw Qa5 QU QHz Qfa QcoA QcT4 QcoB Qcy4 QwG Qgq QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QbS QAA.
Import Qhz QtJ Qgq Qoa.
Import QaJ QwG.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QdV QaX QZ Qa3 Qa6 Qgq Qbb QQ QbL QwG.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QdV QcT0 Qa3 Qyf Qaw Qa5 QU QHz Qfa QcoA QcT4 QcoB Qcy4 QwG Qgq QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QbS QAA Q4l Qdwd QeiB QeiD QeiC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Theorem YmbD(start sys proc:T):mapped start ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yco proc ->exists e m sc,reached Yaf sys YhK e/\Ya e(strlit "msg")m/\ reached Yaf sys YcQ sc/\Ya sc(strlit "m")m/\memory e=memory sc/\clock proc<clock sc.
Proof.
intros M Top At.
pose proof(YJ _ _(proj1 M)_ _ Top)as Cs.
assert(Up:exists e,reached Yaf sys YhK e/\clock proc<=clock e).
{ destruct(Ylmd _ _ _ _ _ sys proc process_callers Cs At eq_refl(Yl2O start sys(proj1 M)Top _))as(c&u&m&ls&In0&Rc&Mc&Me&Enter&Ee&CE).
pose proof(Yay _ _ _ _ CE)as T1.
destruct In0 as[<-|[<-|[]]].
- destruct(Yl2Q start sys(proj1 M)Top _ _ _ _ _ child_route_checked Rc eq_refl)as(en&R0&Steps).
pose proof(YOB _ _ _ _ _ Steps)as T2.
destruct(Ylmd _ _ _ _ _ sys en creation_callers Cs R0 eq_refl(Yl2O start sys(proj1 M)Top _))as(q&v&m1&ls1&In1&R1&_&_&_&_&CE1).
pose proof(Yay _ _ _ _ CE1)as T3.
destruct In1 as[<-|[]].
destruct(Yl2Q start sys(proj1 M)Top _ _ _ _ _ create_route_checked R1 eq_refl)as(e&R2&Steps2).
pose proof(YOB _ _ _ _ _ Steps2)as T4.
exists e;split;[exact R2|lia].
- destruct(Yl2Q start sys(proj1 M)Top _ _ _ _ _ ordinary_route_checked Rc eq_refl)as(e&R0&Steps).
pose proof(YOB _ _ _ _ _ Steps)as T2.
exists e;split;[exact R0|lia]. }
destruct Up as(e&Re&T1).
destruct(Ylmd _ _ _ _ _ sys e route_callers Cs Re eq_refl(Yl2O start sys(proj1 M)Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Yl2V start sys(proj1 M)Top sc Rc)|].
exists e,m,sc.
split;[exact Re|split;[exact Me|split;[exact Rc|split;[exact Mc|split;[subst e;reflexivity|]]]]].
destruct Enter as(vs&_&_&Tick).
subst e;change(clock proc<=clock sc-1)in T1;lia.
Qed.
Theorem YmbE:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys proc msg,reached QG.entry_call start Yaf sys ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->exists n,Yl proc msg 96=panSem.Word n/\w2n n<=262144).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YeF YmbC)))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Lengths)start sys proc msg Top R N Cut.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
set(lower:=0+1).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YLY start lower M(Yac _ _ _ D)U1 P1)as Sources.
assert(Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
destruct(YmbD start sys proc M Top R)as(e&m&sc&Re&Me&Rsc&Mc&Mem&Tsc).
destruct(QeiD.process_exact start sys lower M Top Sources Warm(QeiC.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack) (QeiC.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)e m Re Me proc msg Cut R N)as(-> &Cell).
destruct(Lengths sys sc Top Rsc ltac:(lia))as(m1&Mc1&n&Cn&Short).
unfold Ya in Mc,Mc1;rewrite Mc in Mc1;injection Mc1 as<-.
exists n;split;[|exact Short].
rewrite Cell;unfold Yl in*;now rewrite Mem.
Qed.
End QeiE.
Module QeiF.
Import QcSm Qcy5.
Import Qhz QtJ Qoa QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcd QaH QG Qak Qaj.
Import asm.
Import Qaf QU QhS QaM QaX QZ Qa3 Qa6 Qaj Qrx Qbb QQ QbL Qai.
Import Qa5 QcT1 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qah Qaw Qa4.
Import Qai QY QJ QaH QbJ Qex Qa3.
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
Import Qzk QZ QN QT QU Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import QQ Qaj Qab QbJ QuL QaH Qcd QaA Qaf QG.
Import SourceSemantics.
Import Qah Qak QbL.
Import list.
Import Parameters.
Import QG QbJ Qfv Qao QaH Qap Qaz.
Import QhS Qdu QY QMy QzD Qdg QcT0 Qac QuL Qa3 Qf3 Qrx Qyf QcT1 Qd7 QfN Qai QcT2 Qaw Qa5 QU QHz Qco2 Qj2 Qco4 Qfa QcoA QAA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Import QA1 QuW Qcy4 QaX QJc.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaf sys -> (forall proc msg,lower<=clock proc ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->YbQz proc msg/\Ybn proc msg 40<=budget) ->lower<=clock s ->reached Yaf sys prepared s ->YiPq budget start s.
Proof.
intros D start Top Fund Time Site0;pose proof(YPa start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Yl2W start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YPa start sys Top _ _ At0)as At;pose proof(YPa start sys Top _ _ Enter0)as Enter.
destruct(Yl2X start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbR0 proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybn en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybn,Yl;rewrite Memory;exact Amount. }
pose proof(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeV input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeV input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiPm en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiPn v child rec gas).
{ intros v Eq;apply(YiPo v child rec gas(Yz3 z v _ _ _ Eq Credit)).
unfold spendable,Ybn,Yl;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaB YE preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YCC u s work(YJ _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y1v start lower ->Yii start lower ->reached QG.entry_call start Yaf sys ->budget<=16777216 -> (forall proc msg,lower<=clock proc ->reached Yaf sys Yco proc ->Ya proc(strlit "msg")msg ->Ybn proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yaf sys driver h ->exists ev rec gas,gas<=budget/\ QuL.root_credit h ev rec gas.
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YLY start lower M(Yac _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjQE input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Yl2K sys h(Yl2M start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YPa start sys Top _ _ At0)as At.
destruct(Yl2L sys x(Yl2M start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiPq budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj1a start proc msg lower M Sources Warm Deploy Child Cut(YPa start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct(YjQI input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOm z x ev rec w gas(Yz3 post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcd.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QuL.root_credit last ev rec gas).
{ apply(Yj1A entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(Ykt x ev))as[Quiet|Busy].
- apply(Yz3 x t _ _ _);[|exact Launch].
exact(Yd8k x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj1C e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yj e));rewrite Frame;exact Mx).
assert(Ce:QuL.root_credit e ev rec gas)by(exact(Yz3 x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(Yz3 e t _ _ _(Yj1D e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YCv _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(Yz3 last h _ _ _ End Final)).
Qed.
End QeiF.
Module QeiG.
  Import QcSm Qcy5.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QQ QbL Qai.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qah Qaw Qa4.
Import Qai QJ QaH Qex Qa3.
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
Import Qzk QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QuL QaH Qcd QG.
Import SourceSemantics.
Import Qah Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QMy QzD QcT0 QuL Qa3 Qyf Qai QcT2 Qaw Qa5 QU QHz Qfa QcoA QAA QcT4 QcoB QA1 Qcy4 QaX QJc QeiF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem launch_credit input ctxt s0 k(sys x:T)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y1v start lower ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yce x ->lower<=clock x ->exists ev rec gas,gas<=30000000/\QuL.root_credit x ev rec gas.
Proof.
intros D start U P Pack Setters Auth Top At0 Time.
set(budget:=30000000).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YLY start lower M(Yac _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YPa start sys Top _ _ At0)as At.
destruct(Yl2L sys x(Yl2M start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiPq budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N.
destruct(Yj1a start proc msg lower M Sources Warm Deploy Child Cut(YPa start sys Top _ _ R)N)as(Op& [Small|Sys]);split;try exact Op.
- unfold budget;lia.
- unfold Ybn;rewrite Sys;unfold budget;change(30000000<=30000000);lia. }
destruct(YjQI input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOm z x ev rec w gas(Yz3 post z _ _ _ Same Fund)Geo Snap Store)as Launch.
exists ev,rec,gas;exact(conj Cap Launch).
Qed.
End QeiG.
Module QeiH.
  Import Qb3M Qck2 Qck4 QL9 QRs Q37 Qcgu QbC QaQ.
Import HostMemory.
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
Import QfJ Qb2 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qd6 QJ Qab QyO QcB Qat QaT Qae Qa0 Qco.
Import alignment.
Import QcjR Qab.
Import lemmas.
Import QEP QWk QL9 QRs Qng QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QcF Qaa Qao QQ QaH QfG QyC Qac QJ Qaj Qj5 Qfv QaQ QN Qae Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Import QcdQ Qat Qa0.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import QT.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import Qcat QQ QU QaP QcjV Qa8 QRs Q37 QWk Q3B QcjW Qck4 Qck5 Qcjh QckK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[96].
  Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yji:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yl s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=Yp6 s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg: (forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->24<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:Y7 s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(YmJ s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns -> (forall a,YC fence(w2n first-w2n fence)a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yl;apply K;unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjh.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QWk.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(Q3B.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLS in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitc s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(QcjW.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(YihT s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yca(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(Qck4.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(YihT s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbF s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybq s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(Yits s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YXq s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YOP s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yp6 en tx fence).
{ destruct St as(St&_);refine(YitZ s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YCn fin t tx log End Jf))|].
change((untouched_message msg) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikD e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yl;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(QckK.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
  Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:Y7 s bs tx msg fence first owns ->Yn s hp ->off<=168 ->~List.In off message_offsets -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(YmJ s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.
End Words.
End QeiH.
Module QeiI.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhx Qdp Qbl QT QU Qb4C QcF QQ Qac Qd6 QdK QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3o QcX Qb2 QT Qag Qan Qah QQ Qai Qaf QJ Qcv QaQ QN QG Qb3n Qhp QhG.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaC Qb2 Qas QZ QT QIq QHR QU Q0i QbU QaE QQ Qac Qd6 QJ QcB Qae Qa0.
Import alignment.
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
Import QaC Qas QZ QT QU Q0i Q1F QbU QaE QQ Qac Qd6 QJ Qab Qaj QcZo Q5S QcB Qkq QNX Qae Qbs QE7 Qww.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QaQ Qb2 QQ QN QT Qao QcB Qaj QbMg Qab QaV QcF QJ Qaf QY QfP QdK Qak Qac Qae Qad QU.
Import panProps.
Import Qcap QwE Qcf.
Import HostMemory.
Import QbMW Q2Q QcHH Qdv QbLe Qj5 Qai Qd6 QvW Qas QG.
Import QL9 QWk Q3B QcjW Qcat Qck5 Qcjh QwB QxJ QhV QcB QZI QcZo QcZp Qb3o Q7L QeiH Qyq QclL QclM QQR QclN Qd2 Qd3 Qay QcGr.
Section Words.
Context {Yji:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(msg tx log fence:word 64)(s:T):=YeG tx log s/\(untouched_message msg)s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Yt7 s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qd2.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yap _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(KeyOwn:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbD getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yap _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YepL getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEX YWn]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y5r getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaJ dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yai _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yap _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkG x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YEO x z a v(proj1 Mx));[|exact Ev].
apply(YE1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yh2 child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yrx child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yap _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YD bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbF en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(YnC en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbF u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzs en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(YyN en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Ywz tab key val value Mu Region ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Ywz,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y15 en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeZ(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient -> (forall u,reached move en commit u ->YbF u log) ->YbX bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YQq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YO7 en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YLr en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(YivJ en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Words.
End QeiI.
Module QeiJ.
  Import lemmas.
Import QEP QWk QL9 QRs QaE QeiH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qrj QcF Qaa Qao QaG QaU QQ QaH Qdg QfG QyC Qac Qaq QJ QaV QbD Qj5 Qfv QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcCt Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeG tx log s/\(untouched_message msg)s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia) (fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yd9 ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya1,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YEv f=true ->YN site f args ->reached Ya1 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yej Ya1 en depth_journal Ya1).
{ refine(YhhK en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbD Ya1 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End Words.
End QeiJ.
Module QeiK.
  Import QaE QVh QcjR QWk Qng QeiH QeiJ QQm QbKe Qb3e QbAb QbU Qkf Qbb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QV9 QaU Qbc Qaj QcZ Qdu QbD QWM Qca Qao QaI QaN Qam QZ QU Qck Qag QJ Qaq Qac QQ QbA QG QN QT Qdz Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qr7 QaQ Qj5 QfQ QhA QEC Q2l Qb3c QcF QdK Qb0j QlD Qae QxD Qb3d Qbc QbRC QT QF5 Qv5 QbA QaG QQ Qac QJ Qaj Qdu QN Qlp Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yp3 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp3 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QEP Qcas Qcam QPL Qyc QaV.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yd9 ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaM,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaM en YAg gate ->P gate ->YfoA gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->YyJ f=true ->f<>strlit "memcpy" ->YN site f args ->reached YaM en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->off<>96 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B C N96 Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep)Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yo in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yen6 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YvX s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaM en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yej root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeo2 q)(fun q f=>outside_copy f&&mark q f)root=true ->Yej root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Yeni root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdD no_reads YhH q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YLX _ _ _ _ _ Run Good)as ->.
destruct(YbRg _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRf en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3c.Y2X _ _ _ _ Run)as[v V].
destruct(YMd YYb Ypf dispatch_writer_exclusion YaM FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbQ s t _ _ _ _(Ybg s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbQ s t _ _ _ _(Ybg s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yo in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YLX _ _ _ _ _ Run Good)as ->.
destruct(YbRm _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Ys6 s t _ _(ev+n2w i)%w scratchStart Ms(YdJ s _ ev i SiteEv)ltac:(rewrite Yo by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3c.Y2X _ _ _ _ Run)as[v V].
destruct(YMd Y5x Ypf dispatch_frame_nested YaM FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbQ s t _ _ _ _(YdJ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yo in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcN x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Yeiz x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yab h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymf h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRv f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YhE body(set_locals ls(dec_clock x))a(proj1 Mx) (YbRu x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(YhE body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YTx x _ _ _ _ _ ev _(proj1 Mx)Cur(YZ4 ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbD YaM en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yej YaM en P YAg).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yeng s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymf _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yo by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yaj owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y8S s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ymf _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfo8 mid ev msg).
{ exact(YfoB s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yld mid site x ->YOq site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yld(fun _=>false)YOq(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yd3 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yej YaM en P YaM).
{ refine(Check owns en YaM copy_leaf Y3u Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End Words.
End QeiK.
Module QeiL.
  Import QcjR QWk QaE QeiH QeiJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qa5s QaAL QaEp QlW QJ QQ Qdu Qj5 QfQ Qr7 Qae Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEP Qcas Qcam QkG QhA Qaq Qao QZ Qbs.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgG en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaM en site x ->YN site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(Ybqr _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn2 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVR x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y3l call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YHA call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YvX call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End Words.
End QeiL.
Module QeiM.
  Import alignment.
Import QWR QcjW QcjR QRs QbKZ Qcw QhV QeiH QeiJ QVh QVH.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qcg QhV QaH Qfv Qj5 QcF Qkf Qak QdK QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEP QGy Qcas Qa8 Qao QSX QCx Qcat Qb4D Qa0 Qbl.
Import extra.
Import Qdp QaT Qau QbKZ Qhx QCx Qcw Qa0 Qbl QbKa Qcau.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YBg side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLS side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitc s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(Ylm transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YD bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnw start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YBs x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=Qhx.Ytp \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Yca 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YBs x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaJ dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Words.
End QeiM.
Module QeiN.
  Import QcjR QWk QeiJ QcjX QeiH QeiM QbKe QEC Qck QaG Qv5 QP7 QPL QVh QhA QI5 QacN QbKd QVH Qaq.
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
Import Qas Qau Qfw QaC QaT Qa8 QQ QN QT QJ QaP QaE Qit QdB QcB Qac Qab QIq QHR QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX QwE Qyc Qag QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QG QT QN QQ QJ QqP Qaq QaH Qfv Qj5 QcF QaC QbU Qas Qac QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT.
Import QEP QGy Qcas Qa8 Qao QSX Qaq.
Import extra.
Import QaT Qau Qhx Qag Qcau.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->YyJ(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->reached YaM en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(YfoV q _ args W Outer Here eq_refl). }
unfold YOq in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(YfoT q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(YfoS q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfo6 mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YzF s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfo9 mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YsX key top addresses Al Size)].
Qed.
End Storage.
End Words.
End QeiN.
Module QeiO.
  Import QcjR QWk Qng QaE QeiH QeiJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qv5 Qaj Qab Qaq Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Import Q0j Qb47 QEP QcD4 Qcas Qcam QG Qao Qaa QcF QY.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->YyJ f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold YyJ in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeoy x z f args body ls rt r P lower Yuc account_leaf 5 M _ _ _ Non(Yep0 f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y28 in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(Yenl a A)as[tab ->].
destruct(YSH tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbD body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y3w(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y3v sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbN name _(YbK name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbN _ _(YbK _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YHA sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbN _ _(YbK _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YT5 input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Words.
End QeiO.
Module QeiP.
  Import Qcb3 QcjR QcjS QcjT QcjY QcjZ QcjX Qcja Qcjb QeiH QeiJ QeiK QeiL QeiM QeiN QeiO QVH QWR Qhx Qcax Qcay QaC Qas QSX QXN QfG QcF QVh Qaq QEP Qfr Qg8 QJ QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QbU QaG Qg8 QaH Qdg QfG QyC QJ Qab Qaj QO1 QcB Qfr Qj5 Qfv QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya1 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->reached Ya1 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
End Tail.
End Words.
End QeiP.
Module QeiQ.
  Import QcjQ QWk QcjR Qcjc QaE QeiH QeiJ QeiP Qcjd Qcjf QUN QOE QbIi Q2v QxB Qce QlD Qbn Qc2 Qab Qj5 QSN Qmm QbKc Qcb3 QDi QVH QI5 QWR Qhx Qcax Qcay Qas QSX QXN QfG QcF QVh Qak QEP QJ Qlh QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qmm QU QaG QQ QaH Qdg QfG QyC Qac Qbm Qlh QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzF after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyG head second upper 20 24 ->Data frame head ->YTG call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->YsN after msg bs ->YPr after msg stop ->Ydu after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfo3 depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcA,One)))by(vm_compute;reflexivity).
pose proof(YbD Ya1 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y9z=Some(ValWord msg)).
{ apply(Ye4 call frame 112 msg Active(Ycn call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YsN call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdN raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(YitT call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End Words.
End QeiQ.
Module QeiR.
  Import QL9 QRs QWk Qcjh QaE Qng Qay QeiH Qcjr Q7O QcDb Qcf QbD QfZ QcZ Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qfr Qg8 Qad Qae Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3q Qbc Qaj Qab QSR Qaq QaV Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Import Q0j QEP QcD4 Qcas Qcam QG Qao Qaa QcF QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcjq QHr QTe.
Section Words.
Context {Yji:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya55:forallb(phrase_tree_check Yuc account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YD bs) /\w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeG tx log u/\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Ye8(fun q=>Yuc q||Yme q) (phrase_tree_check Yuc account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YCy s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,Yuc q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaZ o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y28 in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Yenl a A)as[tab ->].
destruct(YSH tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbD body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y3w(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y3v sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbN name _(YbK name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbN _ _(YbK _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI t msg).
{ exact(YHA sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YGx sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvt sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yvh sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YT5 input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbN _ _(YbK _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YT5 input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yej body call Live body).
{ refine(Y1Z body call Live(fun q=>Yuc q||Yme q) (phrase_tree_check Yuc account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdD no_reads YhH a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbD body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeoY body call Live lower Yuc account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcf.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Words.
End QeiR.
Module QeiS.
  Import Qcjs Q3B Qa2 Qng QRs Qay QeiH QeiR Qcjr Qcjn Qau Qah QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaU Qan Q7H QxB Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QbN2 QbJG QVs QaQ QHr QTe Qj5 Qa8.
Section Words.
Context {Yji:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Yk9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->YiY entry written second ->loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbD _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yitm input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YJ _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YQX _ _ _ _ Re)(Yac _ _ _ D)).
pose proof(Yvh entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yq(auth_row written a0))with written in L;lia. }
destruct(YfjQ entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1y o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfuf entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbN _ _(YbK _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Words.
End QeiS.
Module QeiT.
  Import Qcjz QcjW QL9 QRs Qb3 QcjR Qcat QeiH QeiJ Qcjr Q7O Qcjn Qcjo Qcjx.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf Qb3 QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEP QGy Qcas Qa8 QSX QCx Qcat Qb4D Qa0 Qbl Qcjq QTe Qj5 Q5A Qao Qcw Qd6 Qcau QfQ Qb3 Qfr Qg8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Import QbKZ Qdp Qhx QCx Qcjy.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(Ylm field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Yc7 call tx) ->YeG tx log call ->(untouched_message msg)call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yca 20 Kx key end) ->(live z/\Yc7 z tx) /\YeG tx log z/\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YBs x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YBg side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YLS side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaJ) /\Yca(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeG tx log z/\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(YiT call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaJ Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YD bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnw start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yl call msg 152=Word tab);unfold Yl.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Words.
End QeiT.
Module QeiU.
  Import Qcjs Q3B QWk Qck1 Qay Qcjh QeiH QeiR QU Qb2 Qcjo Q7O Qcjn Qau QQ Qad QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qoq Qav Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QaQ QTe Qj5 Q5A Qat QWO Qa8.
Import Qck6 QJi Qbj7 Qd6 Qcw Qoq Qag Qav QlD Q3d QG Qab.
Import lemmas.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynv root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Yca 32 larger hp/\(Yc7 s tx ->Yc7 en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YmJ _ hq hp Hq H)as ->.
destruct(Yitq s t hp clen _ _ _ ret Ms H Cap Clen(YfrF start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymf hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(Ygpn s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YD bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YC].
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Words.
End QeiU.
Module QeiV.
  Import Qcjs Q3B QWk Qay Qcjh QeiH QeiR QU Qb2 Qcjo Q7O Qcjn Qau QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Q5A QZ Qa8.
Import Qck6 QJi Qd6 QlD QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck7 Qck8 Qkf Qbs QeiH QeiU.
Section Words.
Context {Yji:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Yc7 x tx in(forall en x y v dst desc,reached root s Yjj en ->reached Yjj en(Yh guestFn_jset)x ->Yca 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Yc7 s tx ->(live owns t/\Yc7 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yj y=Yj x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Yc7(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(Yitu en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm) (proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm)) (table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm) (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl)))) (message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))Fee St). }
destruct(Same fin t(YI _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd3 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Words.
End QeiV.
Module QeiW.
  Import QaT Qcjs Q3B QWk QhV Qcjh Qck5 Qa0 QeiR.
Import QbJd SiteTracker QaU QbU.
Import Qck9 QckD QbEm QxB QcDR QpN QdK QaV Qdv QaC Qas QJ QeiH QeiV QU Qcjo Q7O Qcjn QvW Qau QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaU Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Q5A QZ Qa8.
Import Qck6 QJi Qd6 QlD QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck7 Qck8 Qbs QeiH QeiU.
Section Words.
Context {Yji:MessageWords}.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA call ->reached YcA call Yi7 hs ->Ya hs(strlit "authority")key ->Yca 20 owns key ->lreach Yi7 hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbX bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcA call(Yh guestFn_jset)x ->YbF x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcA call p x ->Ya x(strlit "addr")key ->Yca 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Yc7 x tx ->(live R y/\Yc7 y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Yc7 s tx ->(live owns t/\Yc7 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Yaa _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVM call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhi9 hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcN u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbD _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply YkX)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex Yjj en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Words.
End QeiW.
Module QeiX.
  Import Qcjs Qck5 Qcjh QHR QIq QeiH QeiR Q7O QckF QckG QNX Q0i Q5S QE7 Q1F QckC Qdv QbLe QckB QcDL Qit Qcjn Qcjo.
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
Import Qas Qau Qfw Qae QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB QbC QcB QFk Q0i Qac Qab Qb4E QIq QHR Qww Qd6 QbU.
Import panLang.
Import Q5S QE7 Q1F Qaj Qbs.
Import QNX Qkf QwE Qyc Qdv QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf Qfr Qg8 QaC Qae QfQ QbU Qas QZ Qac QcB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae Qww QbC.
Import QEP QGy Qcas Q0i Qa8 QSX Qcat Qb4D Qcjq QTe Qj5 Q5A Qao Qd6 Qcau QfQ Qfr Qg8.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbF en log ->mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbX bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Yc7 en tx ->Yc7 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Yc7 en tx ->Yc7 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Yitx start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y15 en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(YnC en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbF u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(Yity start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzs en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(YyN en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Ywz dst key val value Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YI _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End Words.
End QeiX.
Module QeiY.
  Import Qcjs QWk Qcjh QeiH QeiR Qcjr Q7O QcDb QWO Qbs QckI Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QJ QQ Qdu Qj5 Qr7 Qfr Qg8 Qad Qaa QU Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb0j.
Import QcX Qhx.
Import QEP Qcas Qcam Qao Qaa QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjq QHr QTe.
Section Words.
Context {Yji:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YCy ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(Yiu0 s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI y msg).
{ exact(YHA sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YmJ sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGx sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvt sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yvh sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Words.
End QeiY.
Module QeiZ.
  Import QckK Qcjs Qa2 Qng Qag QeiH QeiR Qcjr Q7O QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU QcF.
Local Opaque evaluate Yi guestAst.
Import QxB QUN.
Import SourceSemantics Parameters.
Import QHr QlD Qaa Qae Qad.
Import QpN SiteTracker QTe.
Import QEP Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjo.
Import Qcjl QcdQ QcDa QrE Qyk Qag QhU Qcf Qkf.
Section Words.
Context {Yji:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgP head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Yc7 entry tx ->cache_below entry written -> (live t/\Yc7 t tx) /\cache_below t written/\ (loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(YhiI head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(YhiG head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcO9 _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YpY _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yvh entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbN journal_key _(YbK journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikF entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Words.
End QeiZ.
Module Qeia.
  Import Qcjs Qcju QcjW Qcjh QhV QaT QeiH QeiR QeiS Qcjr Q7O Qcjn Qcjo QbU QU Qaq QckO QbJH Qd6 QaQ Qau Qah QQ QcF Qao QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaU Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QaQ QTe Qj5 Q5A QZ Qa8.
Import Q7C QckP QVG QbMx QaD QP1 QqD Qcjx QaC Qas QCx Qdp Qhx.
Section Words.
Context {Yji:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmK x ->QJ.entry_call x(strlit "recover_authority")[Yts]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child in(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Yc7 x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(YkL owns key)written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Yc7 t tx/\Yca 20(YkL owns key)key/\ (loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YmK(strlit "recover_authority")[Yts])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YmK child[Yts]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(Ydv u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfuX call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaE _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YSH warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YBs call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(YkL owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YAr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=YkL owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YCy fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YmK[Yts]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Words.
End Qeia.
Module Qeib.
  Import Q3B QWk QL9 QRs QaE Qng Qhp QeiH Qcjr Q7O QcDf QcDd Qcjn Qcjo QQW Q5A Qa2 Qah Qfv Qaj.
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
Import Qay QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaT Qa8 QY QQ QN QT Qaf QJ QZ QaP QaE Qit QdB QcB Qac Qab QIq QHR Qaa.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX QhU QwE Qyc Qcv Qag QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L Qah Qd3 Qai QG Qyq.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qas Qyq.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o QcX Qai Qd3 Qan Qhp QhG QY Qbn Qyq.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Q5S Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcGr Q5S QbLe QcGs.
Import QEP QGy Qcak QbIc QaEv QfG Qdg Qao QcHH Qd3 Qcjt QbMw Qaa Qj5 Q5A QZ QWO Qlt Qa8 Qyq.
Import Qcjq Q6e QPL QHr QTe Qcjs QeiH QeiR.
Section Words.
Context {Yji:MessageWords}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaZ r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in live entry/\Yc7 entry tx ->(live t/\Yc7 t tx) /\ (owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeG tx log entry ->(untouched_message msg)entry tx fence ->YeG tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y42 entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yvh entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybd start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y69 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yh2 after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbN key _(YbK key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkG entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yap _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YGj _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y5v depth entry _(YJ _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YdyZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YhiK entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYD entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YhiM entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvt entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y5e child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YV4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(YhpF t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Words.
End Qeib.
Module Qeic.
  Import QRs QWk Qcjh Qay.
Import Q3B QeiH Qcjr Q7O QcEH QcE4 Qcjn QvW Qcjo Qag Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QQ QN QT QJ QaP Qb2 Qit QdB QcB QFk Qac Qab Qb4E QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf QwE Qyc Qag QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY QqP Qa7 Qby Qaq QhV QaH Qfv Qj5 QcF Qkf Qf7 Qec Qak QdK QaC Qae QfQ QbU Qas Qaa Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEP QGy Qcas Qa8 Qao QSX Q0j QCx Qaq Qbn QcX Qcay Qcjq Qcjs QcD8 QHr QTe QWO Q5A QxB QeiH QeiR.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex u/\Yc7 u tx).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YD bs))by(apply YlI;lia).
assert(Hi:w2n(YD bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(Yhj4 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YD bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhhe s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(YhjP s t bs tx msg fence first owns(YD bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvt s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yvh s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(Ylm tab)u ->YN(Ylm tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YD bs)) ->reached YcA origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydx YcA=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkX.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qeic.
Module Qeid.
  Import Q3B QWk QL9 QRs QaE QeiH Qcjr Q7O QcDb QckT Qcjn Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfQ QfG Qbs Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH Qfv ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qhx QaG QSN QPL Qak Qv5 Q5A QWM Qao QxB QlD.
Import QF5 QbA.
Import Qcjq QEP Qcam Qcas QbRC Qbc Qlp.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yp3 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp3 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yp3 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Yc7 call tx ->(live t/\Yc7 t tx) /\ (w2n log+YP<=w2n tx ->YeG tx log call ->(untouched_message msg)call tx fence ->YeG tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yi6 pl bo a \/YiR frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(Yiu7 x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeo5 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhE body call a(proj1 M)(YTx x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YGx call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YvX call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YZ4 frame Fr).
Qed.
End Words.
End Qeid.
Module Qeie.
  Import Qcjs QWk Qcjh Qng QeiH QeiR Qcjr Q7O QcDb QWO Qcjp QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV Qbn QaU QcF Qbj.
Local Opaque evaluate Yi guestAst.
Import QxB QUN.
Import SourceSemantics Parameters.
Import QHr QbJD QbJB Qfr Qg8 QlD Qaa Qad Qbj.
Import QpN SiteTracker QTe.
Import QbKv QEP Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjo QbJd QcDM QcCw Qey Qkf.
Section Words.
Context {Yji:MessageWords}.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yi7=[] /\ allcalls(strlit "validate_authorization_checks")Yi7=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg) /\ YiY s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start YgP head ->lreach YgP head Yi7 m ->evaluate(Yi7,m)=(r,last) ->YaZ r ->lower<=clock last -> (forall q f xs u b ls rt o t,YKw f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yi7 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YCy s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKw f=true ->lreach Yi7 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yf2 _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,YbpF q=true ->lreach Yi7 m q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(YfjM start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(YfjH s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yaa _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yvh s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ymf _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Yvt s mid written second hp _ Pair H Top(Ymf _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YmJ s h0 hp H0 H)as Eq0;subst h0.
refine(YGx s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(Ymf _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YvX s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yo by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yi7 m YVX mid)by(exact(Yqa _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEz YVX mid Joint(fun _=>false)Yiti Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqa _ _ _ _ _ _ At V)as Caller.
pose proof(Yaa _ _ _ _ Caller)as VC.
pose proof(YbD _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yitj f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Yhi3 m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Words.
End Qeie.
Module Qeif.
  Import QaE Qcjg Qcju Qcjh QcjR QeiJ QeiQ QeiS QhV Qck0 QeiT Qcjk Qcjr QckE Q7O QeiW QckH Qdv QeiX QdK QckJ QcDR QeiY Qcjn Qcjl QckL Qaw QeiZ QcDW Qcjo QckM Qcf Qkf QcCw Q7C QckQ Qeia Qcjz Qag Qa7 QcvL QCx Qeib.
Import Qcjs QckS Qby QHS QaC Qas QeiH QeiR Qeic Qyq Qgu QckO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF Qck QO1 QQA Qaw Qr7 Qfr Qg8 QcB QaQ QbKQ Qj5 QaC QbU Qas QfG Qbs Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaV QJ QG QQ QN QT Qac QaH Qfv QU Qai Qbj ProtectedGlobal Qag.
Import Qyq QDi QI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG.
Import QWM QbU Qao.
Import QHr QF5.
Import QbLV Qau SiteTracker QTe QbKu.
Import QckU Qcjq QckV QeiH Qeid Qcjd QcvM QQW QUN QOE QbIi QxB Qce QlD Qbn Qab.
Import Qd3 Qan QaQ Qai Qj5 QSN.
Import Q5A Q2V Qbj.
Import QDi QVH QI5 QHS QWR Qhx Qd6.
Import Q4A QCx.
Import Q2U QaC Qas Qay.
Import QSX QXN QfG Qaw Qaa QcF QVh Qv5 Qck Qag Qaq QEP Qr7 Qfr Qg8 QJ QT6 QGy QwE QQR Qdv Qyq.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw QbU Qbj QaG Qg8 QQ QaH Qdg QfG QyC Qac Qai QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 Qfv QY QaQ QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao QckW QbJH Qd6 Qfr.
Import QckX QckZ Qcka QcDQ Qey SiteTracker QHr QUN QpN.
Import QeiH Qeie.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzF after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyG head second upper 20 24 ->Data frame head ->YTG call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,YiR frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->Yif start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->YsN after msg bs ->YPr after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbX bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbF x log) ->Yc7 after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbj.reached_byte_order _ _ _ _ Global),(Qbj.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yzi after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(Yfoo call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfot written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfgd head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y5e frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YD bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Yc7 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key)x/\Yc7 x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(YkL owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YCy x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach YgP head YmK sc ->QJ.entry_call sc(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach YmK sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Yca 20(YkL owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YCy x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitf after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfgd head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yd3 y bs tx msg fence first(YkL owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcA call b entry ->mapped entry -> (forall field x,reached b entry(Ylm field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key Ydx YcA=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yca 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(Ylm ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=YkL owns selected in YKw f=true ->List.In f loop_readers ->lreach YgP head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(Yiu4 f)key/\Yca 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(Ylm field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key).
{ intros field x Vis Ne.
rewrite(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(Yiu5 entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach YgP head YmK sc ->P sc ->lreach YmK sc q u ->YN q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Yca 20(YkL owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqa _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lq))as Mu.
destruct(YiuC sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YR7 Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuF head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuB head sc y o lower P(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y7t check[Yts;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=YkL owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqa _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(Yp3 f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjq _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuA head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiD f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcA call p x ->Ya x(strlit "addr")key ->Yca 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Yc7 x tx ->(live y0/\Yc7 y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(Yiu2 _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yac _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhi9 m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcN u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjq _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yac _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Words.
End Qeif.
Module Qeig.
  Import QcjR Q3B QcjZ Q2U QvW QhV QeiH QeiJ QeiO Qyq Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QQ QN QT QJ QaP QaE Qit QdB QcB QFk Qac Qab Qb4E QIq QHR QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L QG Qyq.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY QqP Qaq QhV QaH Qfv Qj5 QcF Qkf Qec Qak QdK QaC Qae QfQ QbU Qas Qac Qay QcB QaU Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEP QGy Qcas Qa8 Qao QHS QSX Q0j QCx Qaq Qbn QcX Qyq.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(Ylm tab)u ->YN(Ylm tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkX.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qeig.
Module Qeih.
  Import QcjR Q3B Qng QcjZ Q2U QvW Qhp QhV QeiH QeiJ QeiO Qyq Qfv Qaj.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QN QT Qaf QJ QZ QaP QaE Qit QdB QcB Qab QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX Qkf QhU QwE Qyc Qcv Qag QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L Qd3 Qai QG Qyq.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L QTc Qj5 QcB QT QG QJ Qaf Qae Qas QaC QbU Qyq.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o QcX Qai Qd3 Qhp QhG QY Qbn Qyq.
Import panProps.
Import Qkf.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Qb4D Q5S Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcGr Q5S QbLe QcGs.
Import QEP QGy Qcak Qb9l Qb3m QhA QbIc QaEv QfG Qdg Qao QcHH Qb4D Qaa Qd3.
Section Words.
Context {Yji:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth YaM en ->reached YaM en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaZ r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YJ _ _ C _ _ Hit)as Code.
destruct(Y42 s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybd(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
pose proof(Y69 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkG s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yh2 after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YD bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yap _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(YeoD input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd3 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yh2 after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YV4 s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YQh t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YGj _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y5v depth s _(YJ _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yo by lia;reflexivity).
split.
-- exact(eq_trans(Yf47 input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yo by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Words.
End Qeih.
Module Qeii.
  Import Q2V QcjR QcjS QcjT QcjY QcjZ QcjX QcvQ QcvR QaE QeiH QeiJ QeiK QeiL QeiM QeiN QeiO Qeig Qeih.
Import QP7 QVH QHS QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QfG QkG QcF QVh Qu2 QB9 Qck Qak Qag Qaq QEP Qfr Qg8 Qrj QJ Qca QhA QT6 QGy QwE QQR Qyq.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QbU QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ Qab Qaj QO1 QcB Qfr Qj5 Qfv QY QN QG Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao QcvO QaH.
Import QeiH QeiP.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after Ya1 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya1 depth YaM en ->YgG en(frame+n2w 112)%w) ->YjN7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->QeiP.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yl after frame 112=Word msg ->forall site f args x body ls rt o y,YEv f=true ->YN site f args ->reached Ya1 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(reached_trans _ _ _ _ _ _(YsQ after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycn depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yd9 frame)by(apply Ylw;rewrite<-(proj2 M);apply(Ycn depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yai _ _(proj1 active_writer_table)Ya1 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YEv in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd2C depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yl in*;rewrite Mem;exact NZ)ltac:(unfold Yl in*;rewrite Mem;exact Env)ltac:(unfold Yl in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaM,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbD Ya1 depth site x _ args YaM ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbD Ya1 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbD YaM call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last Qhx.Ytp fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qhx.Ytp Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YfoR u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Words.
End Qeii.
Module Qeij.
  Import Qcjd Qcjf QxB QlD Qab Qhj QaQ Qai Qj5 QSN Qcb3 Qbj QVH QWR Qhx Qcax Qcay QaC Qas Qay QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca QhA QT6 QvW QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao Qhj QaQ Qai Qj5 QSN.
Import Q2V Qbj.
Import QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca QhA QT6 QvW QGy QwE QQR.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca QhA QT6 QvW QGy QwE QQR.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao QcvN QcvM Q2V QSJ QckV Qdg QeiH Qeif.
Open Scope N_scope.
Import QSJ QcvO QcvS QcvN Qcjg QcjR Qcjh Q2V QcvM Qaz Qap QRs Q37 QL9 QeiH QeiJ QeiQ Qeif Qeii.
Section Words.
Context {Yji:MessageWords}.
  Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->YeG tx log s/\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YD bs)(Ydl(YD bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(YkX _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjN9 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,YeG tx log q/\(untouched_message msg)q tx fence ->Y7 q bs tx msg fence first owns ->Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->YeG tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaB YE preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YCC p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(reached_trans _ _ _ _ _ _(YsQ p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya1 depth YaM en ->YgG en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycm _ _ _ U P)as(Up&Pp).
refine(Yu1 start p depth en cut child _ M(Qaw.Yac _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(YsQ p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI depth msg)by exact(Yzi p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Words.
End Qeij.
Module Qeik.
  Import QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas.
Import QSX QXN QfG QbS QcF QVh Qag Qaq QEP QJ QT6 QGy QwE QQR Qyq.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QwB QbU QaG Qah QQ QaH QfG QyC Qac Qai QJ Qab Qaj QO1 QcB Qj5 QbS Qfv QY QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QdC QX6 Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE QwE QL9 QRs Q37 QWk Q3B QwB Qxj QcvP QcvT QclO Qcli QeiH Qeij QeiI.
Import Qaf QdK Qjr Q33 QaJ QeiA.
Section Words.
Context {Yji:MessageWords}.
  Theorem YmbF input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Yce x prologue u ->Yj u=Yj x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 -> (YF x child ->forall m,Yl u child 112=panSem.Word m ->~YiQ u m ->YfuD u) ->forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)start v/\ fee_rows msg tx log fence v/\YF x child/\Yl x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(Yay _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;exact I0).
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(Yhr s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycm _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YVd(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YmbA input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhr x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Ymb8 Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site) (conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qeik.
Module Qeil.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas.
Import QSX QXN QfG QbS QcF QVh Qag Qaq QEP QJ QT6 QGy QwE QQR Qyq.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QwB QbU QaG Qah QQ QaH QfG QyC Qac Qai QJ Qab Qaj QO1 QcB Qj5 QbS Qfv QY QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QdC QX6 Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE QwE QL9 QRs Q37 QWk Q3B QwB Qxj QcvP QcvT QclO Qcli Qeij QeiI.
Import Qaf QdK QeiH QcxS QcxU QcxY QcxZ Qyq.
  Import Qjr Q33 QaJ QeiA.
Section Words.
Context {Yji:MessageWords}.
  Theorem YmbG input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Yce x prologue u ->Yj u=Yj x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 -> (YF x child ->forall m,Yl u child 112=panSem.Word m ->~YiQ u m ->YfuD u) ->forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start v/\ fee_rows msg tx log fence v/\YF x child/\Yl x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(Live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(Yay _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct(YjNp input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep Ts)as((LiveS&Fields&FeeN&_&Active) &_&Cells&_).
assert(FeeS:fee_rows msg tx log fence s).
{ split;[exact(proj1 FeeN)|split;[exact(proj2 FeeN)|]].
apply(message_words_keep p s msg);[|exact KeptP].
intros i I;apply Cells;unfold message_offsets in I;cbn in I;intuition lia. }
destruct Open as(Origin&Names&_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Protect;left;exact I0).
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(Yhr s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycm _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YVd(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YmbA input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhr x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Ymb8 Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site) (conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qeil.
Module Qeim.
  Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QbS QcF QVh Qaq QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaH QfG QyC Qai QJ Qab QO1 QcB Qj5 QbS Qfv QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V Qad QWk Q3B Qxj QclO Q1l Qclj Qaf Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QcxW QcxU QcxS QcxY QcxZ QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QbS QcF QVh Qaq QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaH QfG QyC Qai QJ Qab QO1 QcB Qj5 QbS Qfv QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V Qad QWk Q3B Qxj QclO Q1l Qclj Qaf Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QbS QcF QVh Qaq QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaH QfG QyC Qai QJ Qab QO1 QcB Qj5 QbS Qfv QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QQR Qad QwE QWk Q3B Qxj QclO Q1l Qclj Qaf.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QY7 QaJ QfG QaH QaX Qcz9 QbS.
Import byte.
Import QlN QD5 Qqd QpN Qdu QdC Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QZ QT QKZ Qao QaG Qah QQ Qai QJ Qab QN QG Qad QGf QJM Qcf QcF Qxj Qaf Qaq QjN Qkm.
Import SiteTracker Qpf Qjr QbM.
Import QKO QgO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdC Qaf Qaq QJ QN QBw Qa6p Qa2j QaA3 QdaY Qjz QacV.
Import IRBackCapBuilderShift QKy Qcz9 Q33 Qd1R QcxW QcxS QSJ Qcf.
Import QdaD QdaZ QeiA QeiH QeiI QeiE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
    Theorem prologue_pairs_at(en:T):code en=Yi -> (forall c x args,reached prologue en c x ->YN c(strlit "run_precompile")args ->frame_values x) ->pairs_ok prologue en.
Proof.
intros C Values.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOR)as ->by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
  Theorem YmbH input ctxt s0 k(x u z0 p:T)r msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(0+1) ->YA QG.entry_call start(0+1) ->YbR start(0+1) ->YjRL start(1+1) ->2+1<=clock z0 ->Y9O start x p msg \/YapU start x p msg ->reached Yce x prologue u ->Yj u=Yj x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error -> (forall child m,YF x child ->Yl u child 112=panSem.Word m ->~YiQ u m ->YfuD u) ->w2n msg+176<=scratchStart/\ forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->exists child,YF x child/\Yl x child 112=panSem.Word msg/\Yl v msg 96=Yl p msg 96.
Proof.
intros D start U P Seeds Ret2 Late Cases Pro Same Run NoErr Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _ Pro)as Tu.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
destruct(Ycm _ _ _ U P)as(U2&P2).
set(W:=(fun i v=>v=Yl p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct Cases as[Launch|Launch].
- assert(Seeds2:YbR start(1+1))by(intros high H;apply Seeds;lia).
destruct Ret2 as(Systems&Txs&Rest&_).
destruct(YjNl input ctxt s0 k 1 x p msg D U2 P2 Systems Txs Rest ltac:(lia)Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(Y9N start(1+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
split.
{ pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qeil.YmbG W input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x f D U2 P2 Seeds2 Rp Orders OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia) (fun Ac=>fun m Hm=>Above f m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists f;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
- destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc&Mc&Enter&Route).
pose proof(Yay _ _ _ _ PX)as Tpx.
destruct(YjdL input ctxt s0 k 1 p msg child D U2 P2 Ret2 ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
{ exists o,ls,rt,t,w,lw,sc,els.
exact(conj Ro(conj Ent(conj Open(conj Ep(conj Mo(conj Mw(conj Men(conj Gen(conj WP(conj EP(conj Rc(conj Enter Route)))))))))))). }
split.
{ pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qeik.YmbF W input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x child D U P Seeds Rp OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia) (fun Ac=>fun m Hm=>Above child m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists child;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
Qed.
End Qeim.
Module Qein.
  Import Qd3 Qan QcvK Qhj Qai Qj5 QSN Q5A Qmm QbKc Q2V Qbj QDi QVH QI5 QWR Qhx Q4A Q2U QaC Qas Qay QSX QXN QfG QcF QVh QB9 Qaq QEP QJ Qca QT6 QGy QwE QQR QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca Qmm Qbj QaG QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab QO1 QcB Qj5 Qfv QY QN QG Qbs Qba Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvM QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation initial_dispatch_sites:=(QcvM.initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Theorem YmbI input ctxt s0 k(after last:S)rv frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YD bs)(Ydl(YD bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yl after frame 112=Word msg ->Ydu after frame msg ->YsN after msg bs ->YPr after msg stop ->w2n stop<=scratchStart ->evaluate(YaA,after)=(rv,last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:Yd9 frame)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yl depth frame 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Facts:YsN en msg bs/\Yl en frame 168=Word w/\YzF en msg w).
{ refine(YfoL depth en frame msg bs w Md Cur Cells Rec DepthLink _ ltac:(unfold Yl;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yl in*;rewrite Mem;auto.
- unfold YzF,Yl in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(Yfo3 depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbD Ya1 depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd2C depth x frame msg te q(proj1 Md)Cur(Ycn depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns after c Rec Region M(f_equal snd Copy) (YbJ _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock) (conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End Qein.
Module Qeio.
  Import Qcjd Qcjf QxB QlD Qab Qhj QaJ Qai Qj5 QSN Qcb3 Qbj QVH QWR Qhx Qcax Qcay QaC Qas Qay QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca Qlh QhA QT6 QvW QGy QwE Qcar QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm Qlh QJ Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao Qhj QaJ Qai Qj5 QSN Q2V Qbj Q4A Q2U QaC Qas Qay QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QVH QWR Qhx Q4A Q2U QaC Qas Qay QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca Qlh QhA QT6 QvW QGy QwE QQR QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm Qlh QJ Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao QcvN QcvM Q2V QSJ QckV Qdg Q1l Qcm0 Qcwx.
Open Scope N_scope.
Import QSJ QcvO QcvS QcvN Qcjg QcjR Qcjh Q2V QcvM QRs Q37 QL9 Q1l Qcm0 Qcwb Qcwi Qcwx Qcx0 Qcx1 Qcx2.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem YmbJ input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->evaluate(YaA,p)=(rv,last) ->cut<=clock last ->reached preparation p Ya1 depth ->Yx depth=Yx p ->evaluate(Ya1,depth)=(YdN raised v,finish) ->cut<=clock finish ->depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)child(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)finish.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time To Entry Body T.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YD bs)(Ydl(YD bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(YkX _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Qein.YmbI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p last rv child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as(Sa&Sb).
assert(Sites:YjN7 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child).
{ split.
- intros d Hit;exact(Sa d(reached_trans _ _ _ _ _ _(YsQ p)Hit)).
- intros d en Hit;exact(Sb d en(reached_trans _ _ _ _ _ _(YsQ p)Hit)). }
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
pose proof(reached_trans _ _ _ _ _ _(YsQ p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Order:forall en,reached Ya1 depth YaM en ->YgG en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycm _ _ _ U P)as(Up&Pp).
refine(Yu1 start p depth en cut child _ M(Qaw.Yac _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(YsQ p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Body);pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _(YsQ p)To));lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI depth msg)by exact(Yzi p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body ltac:(destruct raised;simpl;auto)ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
exact End.
Qed.
End Reads.
End Qeio.
Module Qeip.
Import QVH QWR Qhx Q4A Q2U QaC Qas QSX QXN QfG QcF QVh QEP QJ Qlh QT6 QGy QwE QQR Qdv QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QbU QaH Qdg QfG QyC Qai Qlh QJ Qab Qaj QO1 QcB Qj5 Qfv QN QG Qbs QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO Q2V QQR QwE QL9 QRs Q37 QWk Q3B Qxj QcvP QcvT QclO Qcli Q1l Qcx3 Qcm1 Qcx2 Qc7 QcwX Qcx4 Qcx5 Qcx1 Qcm0 Qcx6 QnI Qnq Qms Qln Qau Qa8 QaC QaK Qcwa Qcvy Qcvw Qcx7 Qd1C Qcvz Qckt Qclc Qckc Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqs Qan Qa3 Qcks Qd1E Qd1F Qcd8 Qcd0 QEP Qcwb Qdg Qlh Qd1G QeP QzJ.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd0n.
Theorem YmbK input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish h last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->reached QG.entry_call start YaA p ->QSJ.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(YaA,p)=(rv,last) ->cut<=clock last ->reached preparation p Ya1 depth ->Yx depth=Yx p ->evaluate(Ya1,depth)=(YdN raised v,finish) ->cut<=clock finish ->reached YaA p YkQ h ->Yj h=Yj finish ->YjY9 finish.
Proof.
intros D start U P Rp Open Run Cl To Entry Body Cut Hh Hf.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp&_&_&_&Php&_&HpHi&BsTx&_&_&_&_&BsN&_).
assert(WsN:exists w,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w)).
{ destruct Open as(_&_&_&_& (_& (w&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w;exact Wn. }
destruct WsN as(w&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun a v=>v=memory p a)w bs).
assert(ClearW:@reads_clear W bs tx msg p).
{ intros h0 os fs wrs Ptr Os Fs Wrs r In R b len c0 k0 Pc;destruct Pc. }
assert(BoundsW:forall b len,@read_piece W b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx)by(intros b len Pc;destruct Pc).
pose proof(@ordinary_open_reads W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child Open ClearW BoundsW)as OpenW.
assert(Kept:@reads_kept W log(@Qcx1.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b len Pc;destruct Pc|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]]. }
destruct(@Qeio.YmbJ W input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish last rv child raised v D U P Rp OpenW Kept Run Cl To Entry Body Cut)as(L0& (Links&Journal) &St&_).
destruct OpenW as(Orders&Origin&Names& (Layout&_) &_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
set(owns:=@Qcx1.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[exact(Sub _ _ I)|right;exact I]).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish L0)as(Live&_).
assert(NamesH:YbF h log)by exact(Names _ _ Hh).
assert(NamesF:YbF finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(Active:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yey finish bs tx msg fence first _ owns(proj1(proj1 Live))Sub).
destruct(YitV finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Src ltac:(lia)NamesF St Journal)as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End Qeip.
Module Qeiq.
Import QVH QWR Qhx Qyq Q4A Q2U QaC Qas QSX QXN QfG Qaa QcF QVh QEP QJ Qlh QT6 QGy QwE QQR Qdv QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ QT Qbj Qah QQ QaH Qdg QfG QyC Qac Qai Qlh QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qbs Qba Qco QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO Q2V QQR QaE QwE QL9 QRs Q37 QWk Q3B Qxj QcvP QcvT QclO Qcli Q1l Qcx3 Qcm1 Qcx2 Qc7 Qch QcwX Qcx4 Qcx5 Qcx1 Qcm0 Qcx6 QnI Qnq Qms Qln Qau Qa8 QaC Qaa QbI Qav Qfj Qfe QaK Qcwa Qcvy Qcvw Qcx7 Qd1C Qcvz Qckt Qclc Qckc Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqs Qan Qa3 Qcks.
Import Qd1E Qd1F Qcd8 Qcd0 QEP Qcwb Qdg Qlh Qd1G QeP QzJ.
  Import QaEv QSj Qcvy QcxS QcxU QcxY QcxZ QcyH QcxP QdAx Qd66.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:check_marks[]Ya1=true/\Yg5 Ya1=true/\excludes_site YmI YmR Ya1=true.
Proof. vm_compute;auto. Qed.
  Import QzJ Qd0n.
Theorem YmbL input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h:S)child v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->reached preparation p Ya1 depth ->Yx depth=Yx p ->evaluate(Ya1,depth)=(YdN true v,finish) ->cut<=clock finish ->reached YaA p YkQ h ->Yj h=Yj finish ->YjY9 finish.
Proof.
intros D start U P Rp Orders Open To Entry Body Cut Hh Hf.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(path_mapped _ _ _ _ Mp Hh)as Mh.
destruct Open as(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(reached_trans _ _ _ _ _ _(YsQ p)To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YGj start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:Qyq.wrapper_packet_origin start cut Ya1 depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Depth))))))). }
destruct(QcxP.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD ltac:(unfold Yl;rewrite MemD;exact Env)ltac:(unfold Yl;rewrite MemD;exact Empty)ltac:(unfold Yl;rewrite MemD;exact Zero) (YI9 p depth msg ltac:(unfold Yl;now rewrite MemD)Place)BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&_&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yaw h)by exact(Ycc finish h Hf Links).
assert(NamesH:YbF h log)by exact(Names _ _ Hh).
assert(NamesF:YbF finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yey finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(YitV finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End Qeiq.
Module Qeir.
  Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QG Qak QQ QY Qgy QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw Qhf QaJ QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qfv QfG Qdg Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qau Qbs QN QT QJ QG QQ QY QaX Qac QaT Qaw Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QsJ QN QT QJ QG QQ QY Qac QaT Qaw Qab QaJ QNp QY2 Qb0x Qms Qxj QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Import asm.
Import panLang.
Import QhS QbL QaM QaJ QaH.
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
Import QG QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import alignment.
Import Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Import asm.
Import QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb7 QhS QaH.
Import QbL.
Import Qbs QN QT QJ QG QQ QY QaX Qac QaT Qaw QaJ Qab Qau QsJ Qfv QfG Qas.
Import ffi.
Import QY QaX QaT Qaw.
Import Qab Qau.
Import QLe QNp.
Import QQ Qac Qas.
Import QaH Qak QhS QbL QaM QN QT QJ QG Qb0z QcCk QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL Qfv.
Import extra.
Import option.
Import list.
Import QfG.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt8 QqP QG QQ Qaw Qab Qiz Qas QN QT QaX Qj5 QJ.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD Qdg QcT0 Qa3 QcE Qb7 Qaw Qfa QcT4 QcoB Qcy4 QaX QY7 QJc.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD Qdg QcT0 Qac Qa3 Qaw Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QbS.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD Qdg QcT0 Qac Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE Q4l QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS QcF QVh Qak QEP QJ QGy QwE QQR QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaH Qdg QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QcxU QcxS QcxY QcxZ QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS QcF QVh Qak QEP QJ QGy QwE QQR QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaH Qdg QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS QcF QVh Qak QEP QJ QGy QwE QQR QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaH Qdg QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QQR QwE QWk Q3B Qxj QclO Q1l Qclj.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QY7 QaJ Qdg QfG QaH QaX QbS.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qaw Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QT QKZ Qao QQ Qac QJ Qab QY QN QG QGf QJM QcF Qxj QF9 QjN Qkm.
Import SiteTracker Qpf QbM.
Import QKO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QBw Qa2j Qjz QacV.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD Qdg QcT0 Qac Qa3 QcE Qb7 Qaw Qfa QcT4 QcoB Qcy4 QaX QJc.
Import QcT7 QcO IRBackCapBuilderShift QKy.
Import QeiA QeiE QeiG Qeim.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qd1R Qd0n QdB0 QehA.
Local Abbreviation undo:=(Yh guestFn_state_restore).
  Theorem YmbM:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->let start:=set_clock k s0 in forall sys p,reached QG.entry_call start Yaf sys ->reached Yaf sys preparation p ->YbY preparation p undo QIb.YIj).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_))E start sys p Top At x r t w Path Mx.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6(set_clock k s0)M Base(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycm QG.entry_call _(0+1)U1 P1)as(U&P).
change(0+1+1)with(1+1)in U,P.
destruct(Meter 0 U1 P1)as((_&Cuts) &_).
destruct(Cuts(N.le_0_l _))as((_&Ret2&_) &_).
change(0+1+1)with(1+1)in Ret2.
destruct(YlzY start sys p(proj1 M)Top At)as(Rp&PP&msg&Cases).
assert(Rq:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Top At).
pose proof(path_mapped _ _ _ _ M Rq)as Mp.
destruct(YlzV p x(proj1 Mp)Path)as(depth&finish&h&exn&Ad&Mem&Raised&Ah&Hf&Xf).
assert(Lf:3<=clock finish)by exact(Ykjk 3 s0 k Ya1 depth _ finish E(reached_trans _ _ _ _ _ _ Rq Ad)Raised).
assert(Lp:3<=clock p).
{ pose proof(evaluate_clock _ _ _ _ Raised);pose proof(Yay _ _ _ _ Ad);lia. }
pose proof(reached_trans _ _ _ _ _ _ PP Ah)as Hh.
assert(Live:YjY9 finish).
{ destruct Cases as[Made|(child&Route)].
- destruct Made as(o&ls&rt&child&t0&w0&lw&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&Rw).
pose proof Ret2 as(Systems&Txs&Rest&_).
destruct(created_message_opened input ctxt s0 k 1 w0 o t0 p lw ls rt child msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&_&_&Entry&Inc&OpenS&_).
pose proof(Y9N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
exact(Qeiq.YmbL input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p depth finish h child exn D U P Rp Orders OpenS Ad Mem Raised ltac:(lia)Hh Hf).
- destruct(YjdL input ctxt s0 k 1 p msg child D U P Ret2 ltac:(lia)Route)as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
destruct(evaluate(YaA,p))as[rv last]eqn:Run.
pose proof(Ykjk 3 s0 k YaA p rv last E Rp Run)as Ll.
exact(Qeip.YmbK input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish h last rv child true exn D U1 P1 Rp OpenS Run ltac:(lia)Ad Mem Raised ltac:(lia)Hh Hf). }
refine(QdLu.live_entry_credit finish x _ Live(eq_trans Xf Hf)r t w).
change(mapped(Yj finish));rewrite<-Hf,<-Xf;exact Mx.
Qed.
Theorem YmbN:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys p,reached QG.entry_call start Yaf sys ->reached Yaf sys preparation p ->YbY preparation p undo QIb.YIj).
Proof.
refine(YWT 3 _ _ YmbM _).
intros input ctxt s0 k C B start sys p Hs Hp x r t w At M Run N W.
pose proof(Y5m _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs(reached_trans _ _ _ _ _ _ Hp At)))as Cs.
refine(B(raised 3 sys)(raised 3 p)(YxA 3 _ _ _ _ Hs)(YxA 3 _ _ _ _ Hp)(raised 3 x)r(raised 3 t)w(YxA 3 _ _ _ _ At)M(YDG 3 _ _ _ _ Run N)N _).
rewrite(Y6t _ 3 undo x Cs);exact W.
Qed.
End Qeir.
Module Qeis.
  Import Qbs QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Import Parameters.
Import QG Qak QY Qgy QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ Qhf QaJ QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qnh Qfv QfG QaG Qao.
Import Qcd Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QdC QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qau Qbs QN QT QJ Qag QG QY QaX Qac QaT Qaw Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QsJ QN QT QJ Qag QG QY Qac QaT Qaw Qab QaJ QNp Qb0x Qms Qxj QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qcd QaH QG Qak.
Import asm.
Import panLang.
Import Qaf QhS QbL QaM QaJ QaH.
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
Import QG.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import Qnh Qfv QfG Qcd.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcd QaH QG.
Import asm.
Import QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb7 QhS QaH.
Import QbL.
Import Qcd.
Import Qaa Qbs QN QT QJ Qaf Qag QG QY QaX Qac QaT Qaw QZ QaJ Qab Qau QsJ Qnh Qfv QfG Qas.
Import ffi.
Import QY QaX QaT Qaw QZ.
Import Qab Qau.
Import QLe QNp.
Import Qag Qac Qas.
Import Qcd QaH Qak QhS QbL QaM QN QT QJ Qaf QG Qb0z QcCk QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Qaf.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL Qfv Qcd.
Import extra.
Import option.
Import list.
Import QZ Qnh QfG.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt8 QqP QG Qaw Qab QZ Qiz Qas QN QT QaX Qj5 QJ Qaf Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qf3 QcE Qb7 Qaw Qfa QAA QcT4 QcoB Qcy4 QaX QY7 QJc Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD QcT0 Qac Qa3 Qf3 Qaw Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QbS QAA.
Import Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD QcT0 Qac Qa3 Qf3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QAA Q4l QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS Qaa QcF QVh Qak Qag QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qaf QjX Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QcxU QcxS QcxY QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS Qaa QcF QVh Qak Qag QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qaf QjX Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS Qaa QcF QVh Qak Qag QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QQR QwE QWk Q3B Qxj QclO Q1l Qclj Qaf QjX.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QY7 QaJ QfG QaH QaX Qcz9 QbS.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qaw QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QZ QT QKZ Qaa Qao QaG Qac QJ Qab QY QN QG QGf QJM Qag QcF Qxj Qaf QF9 QjN Qkm.
Import SiteTracker Qpf Qjr QbM.
Import QKO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdC Qaf QJ QN Qak QBw Qa2j QdaY QjX Qjz QacV Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD QcT0 Qac Qa3 Qf3 QcE Qb7 Qaw Qfa QAA QcT4 QcoB Qcy4 QaX QJc.
Import QcT7 QcO IRBackCapBuilderShift QKy Qcz9 Q33 Qnh.
Import QdaZ QeiA Qdwd QeiE QeiG Qeim.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Theorem YmbO:covered_starts(fun _ _ s0 k=>fst(evaluate(QG.entry_call,set_clock k s0))<>Some panSem.Error).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
rewrite Run;cbn[fst];intros ->;exact Good.
Qed.
Theorem covered_start_pairs:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->let start:=set_clock k s0 in forall sys x entry,reached QG.entry_call start Yaf sys ->reached Yaf sys Yce x ->reached Yce x Yh3 entry ->Yj entry=Yj x ->pairs_ok Yh3 entry).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YeF(Yad _ _ YmbE YmbO))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6(set_clock k s0)M Base(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycm QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Top At0)as At.
pose proof(Yay _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(start_pairs entry(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(reached_trans _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(reached_trans _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(Ykjk 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(Yay _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdMZ panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(YiC _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiQ4 input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YF x child ->Yl u child 112=panSem.Word m ->~YiQ u m ->YfuD u).
{ intros child m Ac Hm Busy;unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(Ymb9 input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjRM _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(Ylmh start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(YmbH input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YTc input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yl p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yl;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(prologue_pairs_at u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yl u q i=Yl x q i)by(intros;unfold Yl;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(YmbB input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia) (eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yl v ev' i=Yl x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yl;apply Kept;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yl x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybn in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End Qeis.
Module Qeit.
  Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QG Qak Qgy QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qfv QfG Qao.
Import Qcd Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qau Qbs QN QT QJ QG QaX QaT Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QsJ QN QT QJ QG QaT Qab QNp QY2 Qb0x Qms Qxj QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import panLang.
Import QhS QbL QaM QaH.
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
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfv QfG Qcd.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcd QaH QG.
Import asm.
Import QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhS QaH.
Import QbL.
Import Qcd.
Import Qbs QN QT QJ QG QaX QaT Qab Qau QsJ Qfv QfG Qas.
Import ffi.
Import QaX QaT.
Import Qab Qau.
Import QLe QNp.
Import Qas.
Import Qcd QaH Qak QhS QbL QaM QN QT QJ QG Qb0z QcCk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL Qfv Qcd.
Import extra.
Import option.
Import list.
Import QfG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt8 QqP QG Qab Qiz Qas QN QT QaX Qj5 QJ.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QY7 QJc.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcK.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcK Q4l QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QcxU QcxS QcxY QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QQR QwE QWk Q3B Qxj QclO Q1l Qclj.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QY7 QfG QaH QaX.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QT QKZ Qao QJ Qab QN QG QGf QJM QcF Qxj QjN Qkm.
Import SiteTracker Qpf QbM.
Import QKO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QBw Qa2j QdaY Qjz QacV.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc.
Import QcT7 QcO IRBackCapBuilderShift QKy.
Import QdaZ QeiA QeiE QeiG Qeim.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
Import Qeis.
  Theorem transaction_pairs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys s en,reached QG.entry_call start Yaf sys ->reached Yaf sys Yce s ->reached Yce s Yh3 en ->Yj en=Yj s ->pairs_ok Yh3 en).
Proof.
refine(YWT 3 _ _ covered_start_pairs _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(YxA 3 _ _ _ _ H1)(YxA 3 _ _ _ _ H2)(YxA 3 _ _ _ _ H3)Same(raised 3 e)(YxA 3 _ _ _ _ Re)).
Qed.
End Qeit.
Module Qeiu.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 Qgf Qy4 QwR QXI Qaz Qap Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QQ QbM QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QW2 QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbZ Qaz.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QdTa Qc6 Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QQ.
Import Qap Qaz QT.
Import option.
Import QN QT.
Import QQ Qap Qaz FrameIterationWork QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qgf Qc6 QcM Qw3 QbZ QDw.
Import Qj6 QdWj Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import Qdkj QdVT QdrN QdrP QdrQ QdVL Qdj9 IRPreSettled.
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
Import QT QN QJ QbY Qaz Qap QQ Qc7 QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QG QT QN QJ QQ Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QQ QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QQ QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QW2 QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qe4 Qfy Qgf QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbZ Qaz.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QdPn.
Import Qgf IRBackCapBuilderShift Qj6.
Import Qab QdPp QdQ0 QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QdQ1 QdTc QdPl Qyd.
Import QdXC Qdj9 IRPreSettled.
Import QdTd QdjC QdVL Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdkp QdYD QehK Qehn Qj6 Qkz.
Import QdrS Qeho Qehp.
Import QT QQ QN QbZ Qaz.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qap Qhz QaR Qpu Qc6 QcM QDw.
Import QEp ProtectedGlobal QdVT QKV QdVL.
Import IRPreSettled Qdkp.
  Section Spare.
Context {F:Type}(root:prog 64)(start:state 64 F)(C1 C2 D:N).
Local Abbreviation key:=(strlit "heap_ptr").
Definition spare(p:prog 64)(b:N):=forall(s t:state 64 F)r k,reached root start p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->source_work YE p s=Some k ->room t=room s \/k+(C1+C2)*room t+D<=b+(C1+C2)*room s.
Lemma YmbP key sh e q n:spare q n ->spare(Dec key sh e q)(YE(Dec key sh e q)+n).
Proof.
intros Q s t r k Re M H E S W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;discriminate S].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;discriminate S].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s)z o j(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H B S J)as[P|P];change(room(set_var key v s))with(room s)in P;[left;exact P|right].
lazymatch goal with|-_+_*room ?w+_<=_=>change(room w)with(room z)end;lia.
Qed.
Lemma YmbQ p q a b:globals_check key(routine_keeps_global key 8)p=true ->settled root start C1 C2 p a ->spare q b ->spare(Seq p q)(1+(a+b)).
Proof.
intros O P Q s t r k Re M H E S W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Edge.
destruct(evaluate(p,s))as[o u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W;destruct o as[o|].
- injection E as<- <-;left;exact(proj1(same(globals_check_sound key _(YuO key 8)p O s u _(proj1 M)L))).
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
destruct(P s u _ j Edge M H L eq_refl J)as(X&Y).
pose proof(proj1(same(globals_check_sound key _(YuO key 8)p O s u _(proj1 M)L)))as Eq.
destruct(Q u t r h(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L))(YI _ _ _ _ L M)Y E S Hw)as[X2|X2].
+left;rewrite X2;exact Eq.
+right;injection W as<-;change(1+(j+h)+(C1+C2)*room t+D<=1+(a+b)+(C1+C2)*room s);lia.
Qed.
Lemma YmbR key0 sh f args q a b:routine_keeps_global key 8 f=true ->returned root start C1 C2 f args a ->spare q b ->spare(DecCall key0 sh f args q)(YE(DecCall key0 sh f args q)+(a+b)).
Proof.
intros O P Q s t r k Re M H E S W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key0 sh f args q s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as<- <-;discriminate S);cbn beta iota in W.
assert(Eq:room z=room s).
{ pose proof L as L0;rewrite(proj1 M)in L0;exact(proj1(same(YuO key 8 f O vs body ls rt L0(set_locals ls(dec_clock s))z _(proj1 M)B))). }
destruct(P s body ls rt z _ j Edge M H En B J)as(X&Y).
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q entry y o2 h(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))(YI _ _ _ _ B M)Y Qe S Hw)as[X2|X2];change(room entry)with(room z)in X2;change(room s)with(room s)end.
- left;lazymatch goal with|-room ?w=_=>change(room w)with(room y)end;rewrite X2;exact Eq.
- right;injection W as<-;lazymatch goal with|-_+_*room ?w+_<=_=>change(room w)with(room y)end;lia.
Qed.
Lemma YmbS key0 sh f args q a b d:returned root start C1 C2 f args a ->settled root start 0 0 q b -> @takes F q d ->a+b+D<=(C1+C2)*d ->spare(DecCall key0 sh f args q) (YE(DecCall key0 sh f args q)).
Proof.
intros P Q T Fit s t r k Re M H E S W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key0 sh f args q s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as<- <-;discriminate S);cbn beta iota in W.
destruct(P s body ls rt z _ j Edge M H En B J)as(X&Y).
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q entry y o2 h(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))(YI _ _ _ _ B M)Y Qe S Hw)as(X2&Y2);destruct(T entry y o2(YI _ _ _ _ B M)Y Qe S)as(Gap&_);change(room entry)with(room z)in Gap end.
assert(Fund:(C1+C2)*room y+(C1+C2)*d<=(C1+C2)*room z)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Gap).
right;injection W as<-;lazymatch goal with|-_+_*room ?w+_<=_=>change(room w)with(room y)end;lia.
Qed.
Lemma YmbT p n b:floor_ok p=true ->spare p n ->n<=D ->(forall s,reached root start p s ->calm s p b) ->settled root start C1 C2 p b.
Proof.
intros Fl P Le Q s t r k Re M H E S W;split;[|exact(proj2(Yew p s t r Fl M H E(YOZ r S)))].
destruct(P s t r k Re M H E S W)as[Eq|X];[|lia].
pose proof(Q s Re M H t r k E S ltac:(lia)W)as Y;rewrite Eq;lia.
Qed.
End Spare.
Definition unused:N:=2000000000000.
Import Qdkp QdYD QehK Qehn Qj6 Qkz QdrS Qeho QdVT QKV Qehp.
Local Opaque row_quote stride_quote cquote squote Yi.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ybv witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybv witness_rate root start body n.
Hypothesis Rest:Ybv witness_rate root start read_rest rest_fee.
Lemma YmbU:spare root start witness_rate read_extra unused(YqP true) (YE(YqP true)).
Proof.
unfold YqP.
refine(YmbS root start witness_rate read_extra unused _ _ _ _ _ pre_price rec_price 32 _ _ _ _).
- apply Yl7A;intros ps body rt D.
assert(C:coded(Ye5E true)=Some pre)by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ D)in C;injection C as ->.
exact(pre_low root start Quote Rows Rest).
- exact(rec_flat root start).
- change 32 with(w2n(n2w 32:word 64)+0);apply Yl7r;vm_compute;reflexivity.
- vm_compute;discriminate.
Qed.
Local Abbreviation piece:=(Qehq.piece root start Quote Rows).
Definition index_flat:N:=1600000000000.
Lemma YmbV p a b:spare root start witness_rate read_extra unused p a ->a<=b ->spare root start witness_rate read_extra unused p b.
Proof. intros P L s t r k Re M H E S W;destruct(P s t r k Re M H E S W);[left;assumption|right;lia]. Qed.
Lemma low_index:spare root start witness_rate read_extra unused(Yh guestFn_idx_start_storage)index_flat.
Proof.
eapply YmbV.
- apply YmbP.
do 3(eapply YmbQ;[vm_compute;reflexivity|apply piece;vm_compute;reflexivity|]).
eapply YmbR;[vm_compute;reflexivity| |].
+apply Yl7A;intros ps body rt Dc.
assert(C:coded(strlit "htab_get")=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Dc)in C;injection C as ->.
apply piece;vm_compute;reflexivity.
+eapply YmbQ;[vm_compute;reflexivity|apply piece;vm_compute;reflexivity|exact YmbU].
- vm_compute;discriminate.
Qed.
Theorem index_at_rate b:(forall s,reached root start(Yh guestFn_idx_start_storage)s ->calm s(Yh guestFn_idx_start_storage)b) ->settled root start witness_rate 0(Yh guestFn_idx_start_storage)b.
Proof.
intro Calm;refine(YmbT root start witness_rate read_extra unused _ index_flat b _ low_index _ Calm);vm_compute;first[reflexivity|discriminate].
Qed.
End Index.
End Qeiu.
Module Qeiv.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 Qgf Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM QdPl QdTa Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI Qgf QcM Qw3 QbZ QdKi QiD QDw.
Import Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import QbQ.
Import Qdkj QdVT QdVR QdVU Qdqa QdVL Qdj9 IRPreSettled.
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
Import QT QN QJ QbY Qc7.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QJ Qe4 QiD Qfy Qgf QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QN QbQ QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM QdPl QdPn.
Import Qgf IRBackCapBuilderShift Qj6.
Import Qab QdPp QdQ0 QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QdQ1 QdTc QdPl QyQ Qyd.
Import QdXC Qdj9 IRPreSettled.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QehJ QdYD QehK Qehn.
Import QehY QehZ Qehe.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7t else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7t) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=0.
Lemma rest_paid {F} root(start:state 64 F):QfH.Ycq witness_rate root start(QfH.Ybp ws_layers) ->Ybv witness_rate root start Qj6.read_rest Qeho.rest_fee.
Proof. intro Env;exact(QfH.paid_quote_ok _ _ _ _ _ _ _(QdvM.rest_env root start)Env Qeho.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yhj with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yhj with Some n=>n=?base_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yhj=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+300000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque row_quote leaf_rows YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,QehX.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVO.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra row_quote row_open row_rows Yhj base_price.
Lemma lean_checked L:exists n,cquote lean_extra row_quote row_open row_rows(quick_call L)60 Yhj=Some n/\n<=lean_price L.
Proof.
exact(YmaR lean_extra row_quote row_open row_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yhj base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End Qeiv.
Module Qeiw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qy4 QwR Qxp QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Qak Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QY QW2 QNr QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdkd Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPl QdTa Qc6 Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ Qak.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVR QdVU Qdqa QdVL Qdj9 IRPreSettled.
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
Import QT QN QJ QbY Qac Qc7 Qak QY QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import Qac QbY Qiz Qas QHm QaM Qak QG QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QY QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QY QW2 QNr QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qak Qe4 QiD Qfy QcK QcL Qgf QjG QvS Qy4 QwR Qxp QXI QdJ2.
Import panSem.
Import panProps.
Import QT QN QbQ QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPl QdPn.
Import QcK QcL Qgf QjG IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab Qxp Qak QdPp QdQ0 QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QcL QcK QeT Qdk QdQ1 QdTc QdPl QyQ Qyd.
Import QdXC Qdj9 IRPreSettled.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QehJ QdYD QehK Qehn QdqZ.
Import QehY QehZ.
Import Qeiv.
Local Opaque row_quote leaf_rows YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Local Opaque quick_call lean_price add_fee remove_body_fee.
Import Qdkj.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem tx_build_row L:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z -> (forall q y,List.In q Yxt ->reached YbB z q y ->YmaG L y) ->settled YbB z witness_rate lean_extra Yhj(lean_price L)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(YlWK Ycw YeF)(Yad _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At Compact.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya0 QG.entry_call(set_clock k s0)YMv).
{ intros ps p sh E;change(fst YMv)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjG.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
destruct(lean_checked L)as(price&Q&Small).
refine(QdrY.YlfP YbB z witness_rate lean_extra Yhj price(lean_price L)_ Small).
refine(Yl7T YbB z witness_rate lean_extra row_quote row_open _ row_rows _(quick_call L)_ 60 Yhj _ Q).
- intros p n Qp;exact(YhI _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n Lk Fl Qf;exact(YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf)).
- pose proof(fun p n Qp=>YhI _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n Lk Fl Qf=>YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf))as InnerRows.
pose proof(YhI _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n Lk Sp;destruct(quick_cases L f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Qeiu.index_at_rate YbB z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Qehr.add_at_rate YbB z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>Yldz y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(QehZ.add_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Qehm.remove_at_rate YbB z witness_rate lean_extra _ _);intros y Ry;exact(QehZ.remove_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
Qed.
End Facts.
End Qeiw.
Module Qeix.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QY QW2 QNr QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdkd Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPl QdTa Qc6 Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVR QdVU Qdqa QdVL Qdj9 IRPreSettled.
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
Import QT QN QJ QbY Qac Qc7 QY QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import Qac QbY Qiz Qas QHm QaM QG QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QY QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QY QW2 QNr QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe4 QiD Qfy QcK QcL Qgf QjG QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QN QbQ QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPl QdPn.
Import QcK QcL Qgf QjG IRBackCapBuilderShift Qdk Qj6.
Import Qab QdPp QdQ0 QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QcL QcK Qdk QdQ1 QdTc QdPl QyQ Qyd.
Import QdXC Qdj9 IRPreSettled.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QehJ QdYD QehK Qehn QdqZ.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7t else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7t) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=0.
Lemma rest_paid {F} root(start:state 64 F):QfH.Ycq witness_rate root start(QfH.Ybp ws_layers) ->Ybv witness_rate root start Qj6.read_rest Qeho.rest_fee.
Proof. intro Env;exact(QfH.paid_quote_ok _ _ _ _ _ _ _(QdvM.rest_env root start)Env Qeho.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yhj with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yhj with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque row_quote leaf_rows YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Theorem system_build_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbB z ->settled YbB z witness_rate lean_extra Yhj lean_price).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ YlWO(Yad _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya0 QG.entry_call(set_clock k s0)YMv).
{ intros ps p sh E;change(fst YMv)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjG.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl7T YbB z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yhj _ Q).
- intros p n Qp;exact(YhI _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YhI _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YhI _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Qeiu.index_at_rate YbB z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Qehr.add_at_rate YbB z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>Yldz y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Qehm.remove_at_rate YbB z witness_rate lean_extra _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.
Print lean_price.
Print lean_price.
End Qeix.
Module Qeiy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qxp Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QaM QbM Qac QJ QN QG Qak Q1f Qic Qtu QC9 Qms QzX QF0 QY QNr QL1 QfQ QAF Qfy QaT Qau QdIW QCC QdIi QiD QdPn Qdkd.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac Qc6 Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ Qak.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVR QdVU Qdqa QdVL Qdj9 IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qdkm Qehw QehJ QdYD QehK Qehn QdqZ Qeix.
Local Opaque row_quote leaf_rows YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem covered_build_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z ->settled YbB z witness_rate lean_extra Yhj lean_price).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(YlWK Ycw YeF)(Yad _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya0 QG.entry_call(set_clock k s0)YMv).
{ intros ps p sh E;change(fst YMv)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjG.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl7T YbB z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yhj _ Q).
- intros p n Qp;exact(YhI _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YhI _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YhI _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Qeiu.index_at_rate YbB z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Qehr.add_at_rate YbB z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>Yldz y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Qehm.remove_at_rate YbB z witness_rate lean_extra _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
End Qeiy.
Module Qeiz.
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
Import QT Qap QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4 Qll QJ QY Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM QaL Qfy QXC QcM QdPi QdPn.
Import HostMemory.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab QcK QcL Qdk Qxp Qak Qaf QdPo QdPr Qyd Qc6.
Import QdWk IRPreSettled QdjC.
Import QGF QehE Qdtt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdrb QehF Qdru QehI QehH.
  Local Opaque Ycz YbB source_work.
Import Qdto QehL QdYD Qdu8 Qehj.
  Definition scan_rate:N:=1600000000000.
Lemma normal_limit:Qeix.lean_price=scan_limit.
Proof. vm_compute;reflexivity. Qed.
Definition low_builder:N:=Eval vm_compute in low_price 0 pair_flat.
Definition low_both:N:=Eval vm_compute in Ymaa+(YE account_loop+row_fee)/128+1.
Print low_both.
Lemma scan_linear m d:128*m<=d ->low_price m(pair_flat+Ymaa*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YE account_loop+row_fee<=(low_both-Ymaa)*128)by(vm_compute;discriminate).
assert(V:Ymaa<=low_both)by(vm_compute;discriminate).
change low_builder with(low_price 0 pair_flat);unfold low_price.
revert U V;generalize(YE account_loop+row_fee)low_both Ymaa;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->forall d,(forall z,reached Yaf sys YjD z ->room sys<=room z+d) -> (forall z,reached Yaf sys YbB z ->room sys<=room z+d) ->Ybv scan_rate Yaf sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(transaction_taken Ycw YeF) (Yad _ _(Yb5s Ycw YeF)(Yad _ _ economical_rate(Yad _ _(Qeiy.covered_build_row Ycw YeF)(Yad _ _(Ylzw Ycw YeF)(Yad _ _(Qehl.Ymad Ycw YeF)(Qehi.YmaZ _(Qeiw.tx_build_row Ycw YeF)))))))))).
intros input ctxt s0 k(Facts&Accounts&Pair&Rate&Normal&Rows&Tables&Compact)sys Root d Acc Bound s At Ms Hs.
change(reached Yaf sys YjD s)in At;change(Yd8 scan_rate s YjD(low_builder+low_both*d)).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&_&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yao(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yao(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YZk scan_rate s YjD _ _(QehI.low_counted scan_rate s(pair_flat+Ymaa*d)tx acc m ltac:(vm_compute;discriminate)Ms Hs(Rows sys s Root At)Ts Slot Cell _)(scan_linear(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(Qehu.list_tail sys z scan_rate d);[exact Mz|exact Hz|exact(Pair sys z Root Z)|exact(Tables sys z Root Z)|exact(Bound z Z)| | |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YGi QdYD.witness_rate scan_rate x _ _ _ _ Mx Hx _);[vm_compute;first[discriminate|reflexivity]|exact scan_floor|].
exact(YhI _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
rewrite<-normal_limit;intros x r y w Rx Mx Hx E Nm W.
exact(Yljl _ _ _ _ 1600000000000 0 scan_rate scan_floor ltac:(vm_compute;discriminate) (Normal sys z Root Z)x r y w Rx Mx Hx E Nm W).
- intros L Ready x r y w Rx Mx Hx E Nm W.
exact(Yljl _ _ _ _ 1600000000000 0 scan_rate scan_floor ltac:(vm_compute;discriminate) (Compact L sys z Root Z Ready)x r y w Rx Mx Hx E Nm W).
Qed.
  Theorem low_heap_at rate:scan_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->forall d,(forall z,reached Yaf sys YjD z ->room sys<=room z+d) -> (forall z,reached Yaf sys YbB z ->room sys<=room z+d) ->Ybv rate Yaf sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(Ybk _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YGi scan_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End Qeiz.
Module Qej0.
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
Import Qxw Qbgh QzT QbjD Qas Qcu Qao Qa3 QbjR QY Qbs Qui QlD Qv8 QHR Qab QT QQ QJ QcQH QcQG QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQI QcQG QN QG QaT.
Import words alignment.
Import QcQH QT Qcu Qao QQ QJ QcQG QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit QN QT QJ QaM Qc7 QQ QY QaX QG Qaw Qhf QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT QnN Qao QG Qa8 Qau Qba9 QY Qaw.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QT Q7S Qcu Qao QQ QJ Qab QcWi QN QG Qa3 Qbs QY QjN Qcoo Qcom.
Import SiteTracker QbRC Qxw QcQG.
Import Qcom QbAU QaO QaP Qao QRo Q4E QFg QeL QsL Qab.
Import QPP Qh8 QzF Qui QdKk Qbz Qa4 QaR QaH Qbq.
Import QuH QcK QcL Qdk QeT Qgf Qti QN QT QJ QQ QjS Qap Qaz QY QbL QcE Qaw Qb7 Qfa Qiu Qtf QbS Q8K SiteTracker FrameIterationWork Qb6.
Import QbM.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QG QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork QJN.
Import Qc6 QcM.
Import ListNotations.
Import QMR Qa3 QuH QjS.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Open Scope N_scope.
  Definition YmbW {F}(start:state 64 F):Prop:=forall head u,reached QG.entry_call start driver head ->YmL head ->clock head<>0 ->evaluate(YR,dec_clock(Yc9 head))=(None,u) ->~YmD u.
Theorem YmbX:covered_starts(fun _ _ s0 k=>YmbW(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 3 _ Ycw)(Yl6 3 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&_).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as Bs.
destruct(Yf6(set_clock(k+3)s0)M Bs(Yf7 _(proj1 M)Sites))as(U&P).
assert(Eq:set_clock(k+3)s0=YdT 3(set_clock k s0))by reflexivity.
set(late:=set_clock(k+3)s0)in*.
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
pose proof(proj1(proj2 Above0))as Heads1.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQu late(0+1))by(intros q Late R;exact(YH5 input ctxt s0(k+3) (0+1)D(YiC _ _ Setters) (proj1(Ym2 late 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
intros head u At Done Nz Run Active.
pose proof(Yi4 3 _ _ _ _ At)as Hd;rewrite<-Eq in Hd.
pose proof(YZ6 3 _ _ _ _ Run ltac:(discriminate))as Run3.
assert(Dec:YdT 3(dec_clock(Yc9 head))=dec_clock(Yc9(YdT 3 head))).
{ change(set_clock((clock head-1)+3)(Yc9 head)=set_clock((clock head+3)-1)(Yc9 head)).
replace((clock head-1)+3)with((clock head+3)-1)by(clear -Nz;lia);reflexivity. }
rewrite Dec in Run3.
assert(First:Yan Yar(Yc9(YdT 3 head))=true).
{ unfold Yan;change(eval(Yc9(YdT 3 head))Yar)with(Some(ValWord(n2w 1:word 64)));cbn.
destruct(clock head+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|vm_compute;reflexivity]. }
pose proof(Qbq.prefix_next _ _ _(Qbq.prefix_entry(YdT 3 head))First Run3)as Px.
assert(On:Yan Yar(YdT 3 u)=true).
{ destruct Active as(w&G&W);unfold Yan;change(eval(YdT 3 u)Yar)with(eval u Yar);rewrite G.
unfold ValWord;cbv beta iota;destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|].
change(clock(YdT 3 u))with(clock u+3);destruct(clock u+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|reflexivity]. }
assert(Late:2<=clock(YdT 3 u))by(change(2<=clock u+3);lia).
pose proof(Yj3x input ctxt s0(k+3)0(YdT 3 head) (YdT 3 u)D U1 P1 Roots1 Heads1 Hd Done Px On ltac:(lia))as(_&Same).
pose proof(evaluate_clock _ _ _ _ Run)as Less;change(clock u<=clock head-1)in Less.
apply(f_equal(@clock _ _))in Same;change(clock u+3=clock head+3)in Same;lia.
Qed.
  Definition YmbY terminal:=2+(1+((8+terminal)+2)).
Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem YmbZ root x:YmbW start ->reached QG.entry_call start root x ->Ybv rate root x YR terminal ->forall head,reached root x driver head ->mapped head ->has_heap head ->YmL head ->Yd8 rate head driver(YmbY terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb9(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb9 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(Yd8 rate(Yc9 head)Yb9(8+terminal)).
assert(Site:reached root x Yb9(Yc9 head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Yc9 head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~YmD y ->has_heap y ->evaluate(Yb9,y)=(r,t) ->source_work YE Yb9 y=Some h ->h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(Ykfp y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:YmD s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
pose proof On as(v&G&NZ).
unfold Yb9 in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE YR(dec_clock s))as[j J].
assert(Inside:reached root x YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaR,J in W;change(YE(While Yar YR))with 4 in W.
destruct(YaB YE Yb9 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai6 _ _ _ B)].
change(While Yar YR)with Yb9 in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k.
pose proof(Once head u(reached_trans _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End Qej0.
Module Qej1.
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
Import QU QT Qap QQ QN QbQ Qbt QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import panSem panProps.
Import QaR Qe7 QU Qaz QbZ Qap QT QN QdX Qfb Qpu QbQ QJB QHI Qik QJh Qbt QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QzV QaR QbZ.
Import QJ.
Import Qfb FrameIterationWork.
Import QiX.
Import Qbb QT QN QQ Qap Qaz Qa6 QuX QbZ.
Import QU.
Import Qc6 QdX Qga QcM QIH QoG QdNf Qeh8 Qrk Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy QvS Qy4 QwR QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt QU Qex Qa4 QaP QAU Qos QQ QdL QHs QHx QJS QJT QI6 QHk QHt QEo QJU QJG QIl QHu QBb QBE Qgk Qzt QgU Qem.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAK QCn QgV Qic Qfa QcO Qpy QsT QAm QkT QN QFX QGr QIh QaH Qap Qaz.
Import QJ FrameIterationWork.
Import QI8 QaR QzC Qgf Qa3 QHv QIX QKx Qdu Qc6 QcM QKu QLA QsU QtU.
Import QsU QtU QoG QJc QNI Qfa QOH QdkF.
Import QO4 Qvr Qn1 Qik Qoe.
Import Base.
Import Qbt Qap QN QT QU QQ QbQ QdX Qfb Qik Qga Qoe Qn1 Qpi QsA QrO.
Import Lia List.
Import QdX Qbt QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr QEp Qkz Qnf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=Yd0 f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=Yd0 f(strlit "alloc")||Yd0 f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAE.YDq evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAE.Yzr evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YDq evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(Ydr f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YDq evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(Ydr f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAE.Yzr evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(Ydr f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAE.Yzr evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAE.YDq evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAE.Yzr evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes(c:word 64):32<=w2n(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2)mod 18446744073709551616=2*q/\r=q)by(exists(((a*2)mod 18446744073709551616)/2),(((a*2)mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q&_& -> &_);lia.
Qed.
Lemma alloc_entry:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP(locals s) (strlit "ncap")=Some(ValWord(word_mul c(n2w 2))).
Definition eats(I:state 64 F ->Prop)p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s/\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I(Dec key sh e q)d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;exact(Q(set_var key v s)z o(K s v Is Ev)M H B S).
Qed.
Definition still(p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->QcM.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(Yl5M p s u _ St L S)as X;discriminate X.
- destruct(Yew p s u None Fl M H L eq_refl)as(X&Y).
assert(Iu:even u)by(destruct Is as(c&C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(YI _ _ _ _ L M)Y E S)as(X2&Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->eats even q b ->eats even(DecCall key sh(strlit "alloc") [e]q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite<-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(Y5c en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YI _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:QcM.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(Yew p s t r Ok M H E(YOZ r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats(fun _=>True) (Yh guestFn_htab_grow)32.
Proof.
refine(eats_dec _(fun _=>True)_ _ _ _ _ _(fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP(locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as<-;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v(c&C)_;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w(c&C)Ev;cbn[eval]in Ev.
replace w with(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as<-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match YaN YoV(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yb7 F YE(Yh guestFn_htab_grow)grow_flat.
Proof. refine(Ykeb YoV "htab_grow" _ _ YGd _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Yby Qeh8.lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(Ydr m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=Qeh8.lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End Qej1.
Module Qej2.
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
Import List.
Import QQ QJ QcM Qfb Qga QPY Qeh8 Qkz Qnf Qej1 QdkU Qpn.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdVI QdXZ Qng.
Definition reef_rows:=known(setters|+ (strlit "htab_del",1255862677366)) [].
Definition reef_loops:=Yl5F(fun _ _ _=>None).
Definition rollback_rows:=Ygn Qeh8.lean_rate reef_rows reef_loops[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition rollback_quote p:=awalk Qeh8.lean_rate reef_rows reef_loops[]rollback_rows 200[]p.
Definition pass_fee:=Eval vm_compute in match rollback_quote journal_body with Some n=>n|None=>0 end.
Print pass_fee.
Lemma quote_checked:awalk Qeh8.lean_rate reef_rows reef_loops[]rollback_rows 200[]journal_body=Some pass_fee.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma reef_valid:holds root start reef_rows.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(Ylu _ _ _ _ _ _(Yl6w F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma loops_valid:YBe root start reef_loops.
Proof. apply YkVE,Yl5G;intros l e q n Q;discriminate. Qed.
Lemma rollback_valid:List.Forall(Yby Qeh8.lean_rate root start)rollback_rows.
Proof.
unfold rollback_rows;apply YOv;[exact reef_valid|exact loops_valid|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque rollback_rows journal_body awalk pass_fee reef_rows reef_loops.
Lemma rollback_alive s:reached root start journal_body s ->mapped s ->has_heap s ->YcD Qeh8.lean_rate s journal_body pass_fee.
Proof.
intros R M H;refine(YkaC Qeh8.lean_rate reef_rows reef_loops[]rollback_rows root start reef_valid loops_valid(List.Forall_nil _)rollback_valid 200%nat journal_body[]pass_fee s quote_checked R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End Qej2.
Module Qej3.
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
Import Qab QaZd QaM QaX QaP Qw9 Qau QaCn.
Import QN QT QJ Qe4 Qfy QvS Qy4 QwR QXI QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 Qbf FrameIterationWork QG.
Import QU QcG QQ Qng QbBy QaE QazV QazW QbBw ProtectedGlobal QbZ.
Import Q5v QdL0 QcM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeh8 Qkz QdXZ Qej2.
Import Lia.
Local Opaque restore_pass pass_fee.
Theorem reef_loop {F} root(start s:state 64 F):reached root start YEG s ->mapped s ->has_heap s ->Yd8 Qeh8.lean_rate s YEG(restore_pass+4+(4+pass_fee)*YB2 s).
Proof.
intros At M Hp.
refine(paid_early_exit Qeh8.lean_rate root start journal_guard journal_body(fun st n=>n=YB2 st)pass_fee restore_pass _ _ _(YB2 s)s At M Hp eq_refl).
- apply YrG;[vm_compute;reflexivity|].
intros x r t k _;exact(@Yeg F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+exact(proj1(rollback_alive root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+exfalso;exact(YiD journal_body eq_refl x t _ E).
- intros st n v res u _ Map ->Guard Nz Pos Run Nt.
assert(Positive:0<YB2 st).
{ destruct(Yaps st v Guard Nz)as(snap&len&S&L&Less);unfold YB2,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiD journal_body eq_refl(dec_clock st)u _ Run).
+exists(YB2 u);split;[exact(Yapt(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.
Definition loop_fee:=restore_pass+4+(4+pass_fee)*YbO.
Definition reef_fee:=Eval vm_compute in 1+(loop_fee+2).
Print reef_fee.
Theorem reef_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->Ybv Qeh8.lean_rate QG.entry_call start(Yh guestFn_state_restore)reef_fee.
Proof.
intros start Decl M.
change(Ybv Qeh8.lean_rate QG.entry_call start(Seq YEG(panLang.Return(Const(n2w 0)))) (1+(loop_fee+2))).
apply paid_seq.
2:{ apply YrG;[vm_compute;reflexivity|].
intros x r t k _;refine(@Yeg F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(YeZc before initial Decl)as(Count&Cap).
destruct(YeZX start(proj1 M)Count)with(p:=YEG)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfHA start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfH2 start u(proj1 M)R).
- exact At.
- intros r t k E G W;destruct(reef_loop _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold loop_fee;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End Qej3.
Module Qej4.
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
Import Qau Qa8 QaP Qf4 QaM QJ Qab Qak Qxb Qiz.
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
Import Qtu Qms QzX Qaw QNr QL1 QSO QuD.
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
Import QG QN QaM QcO Qak QJ Qab Qaw Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QG QN QJ QaT Qau Qas Qab ProtectedGlobal Qaw QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QeT QcE Qb7 QdPP QdOj QdOk QdOi QdOn Qdh4 QcM QfH QdPD Qkw Qgf QdPK Qak QbY QG8 QdPQ QdSU QdVw QdVx QdWf QdWh Qw3 QdWp QGF QdWr QduH QuH QdX5 QdW3 QOH Qtg QtK QdVZ QegR Qeh1 QdjS Qdjm Qdjo Qdk1 Qeh7 QdkW QdkX Qdkb Qehy.
Import QdVZ Qei4 Qei0 Qdky.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QcE Qb7 QdJO QcL.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Import QegR.
Definition frame_input:=covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yaf sys ->Ybv 1600000000000 Yaf sys(Yh guestFn_run_frames)joint_frames_total)).
Section FromFrames.
Hypothesis Low:frame_input.
Theorem tx_frame_seed:Yjy YDS YDp ->YI3 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yaf sys ->Ybv band_tx_rate Yaf sys(Yh guestFn_run_frames)joint_frames_total) /\ Ybv band_tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qegy.capped_flat).
Proof.
intros A C;refine(Ybk _ _ _(Yad _ _ Low(Qegy.capped_delegation(YkiP(Y9E(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R&D);split;[|exact D].
intros sys Root s Re M H.
refine(YGi 1600000000000 band_tx_rate s _ _ _ _ M H(R sys Root s Re M H));vm_compute;[discriminate|reflexivity].
Qed.
Theorem warm_tx_paid:Yjy YDS YDp ->YI3 ->Yx9 both_rate YdI both_iteration_flat.
Proof.
intros G Bl;assert(D:Yktt)by(refine(Ybk _ _ _(Yktq Ycw YeF));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _(Yad _ _ Ygd Ycw)YlVM) (YlVF Ycw YeF))(Yad _ _(Yksw G Bl)(Yad _ _(Yad _ _ covered_row_counts Qdjd.YlUk)(Yad _ _(Yad _ _ covered_receipt(Yad _ _ QdXZ.state_restore_covered(Yad _ _ Qeh9.YlzL(Yad _ _ Qeir.YmbN Qeit.transaction_pairs))))(Yad _ _(transaction_merge_work Ycw YeF)(Yad _ _(Qeiz.low_heap_at Ycw YeF band_tx_rate ltac:(vm_compute;discriminate))(Yad _ _(Yad _ _(transaction_merge_delta Ycw YeF)D)(Yad _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k((((Setup&Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yac _ _ _ Setup)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(YlW4 credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(Ymag _ M B U P) (fun x R=>YkVf _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx(Destroy x Rx) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(YdT 1 z)(Yi4 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(YdT 1 z)(Yi4 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.
Print warm_tx_bound.
End FromFrames.
End Qej4.
Module Qej5.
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
Import QN QT QU QaB Qax QQ QaP Qad Qae QJ Qaf QY QG QaS QaT Qch Qaq QbI Qav QlJ QkC QfT QbY Qci Qfj Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 Qdr Qpa QdJP Qdkt QiP Qfe.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=> (bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")) || (bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")) || ((bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new")) |_=>false end.
Lemma hot_tables:forallb(YaF hot YmW)(functions guestAst)=true/\ forallb(YaF hot YjX)(functions guestAst)=true/\ excludes_site hot YjX YgB=true/\ forallb(YaF hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start 0.
Hypothesis P:YA QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:check_marks[]p=true ->Yg5 p=true ->excludes_site YmI YmR p=true ->prefix_target hot[]p=Some q ->hot q=true ->reached QG.entry_call start p s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YlWQ _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaK low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:Ybdu p s low 0).
{ apply(Ybdx p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(Ybdq p s lower(Ylf low)C(Y2o p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(Ybdq p s 0(Ylf low)C(Y2o p s low C NoInit 0 Saved)hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaK low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:YZ u).
{ refine(Yli hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yn u ptr)in Ptr.
assert(hp=ptr)by(unfold Yn in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
Import QdF QkB Qag.
Definition Ymba(_:funname):bool:=false.
Lemma Ymbb:keeps_key(strlit "heap_ptr")Ymba(Yh guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ymbc:forallb(Qag.entry_ok(strlit "heap_ptr")Ymba)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yab p(n2w 176)) /\w2n p+176<=w2n(Yab p(n2w 176)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 176)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YM2 in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYE in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ymbb as Sf;pose proof Ymbc as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yap _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 176:word 64))with 176 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yn;cbn[YcU empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
Lemma Ymbd {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yab p(n2w 200)) /\w2n p+200<=w2n(Yab p(n2w 200)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 200)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YM2 in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYE in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ymbb as Sf;pose proof Ymbc as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yap _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 200:word 64))with 200 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yn;cbn[YcU empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 200)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab p(n2w 200))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
End Qej5.
Module Qej6.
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
Import QN QT Qax QQ QaP Qad Qae QJ Qaf QG QaT QkC Qcv QbY Qoy Qac QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 QdJP Qdkt QiP Qdkv Qej5.
Lemma Ymbe {F} root(start s t:state 64 F)q ret h:mapped s ->heap_at s h ->reached root start(DecCall(strlit "te")One(strlit "te_new")[]q)s ->evaluate(DecCall(strlit "te")One(strlit "te_new")[]q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+200<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Ymbd en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yab h(n2w 200));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
Lemma Ymbf {F} root(start s t:state 64 F)q ret h:mapped s ->heap_at s h ->reached root start(DecCall(strlit "m")One(strlit "msg_new")[]q)s ->evaluate(DecCall(strlit "m")One(strlit "msg_new")[]q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+176<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(msg_new_heap en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yab h(n2w 176));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
Definition Ymbg:=Eval vm_compute in match prefix_target hot[] (Ydn false)with Some p=>p|_=>panLang.Skip end.
Definition Ymbh:=match Ymbg with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ymbi:=Eval vm_compute in match prefix_target hot[]Ymbh with Some p=>p|_=>panLang.Skip end.
Definition Ymbj:=match Ymbi with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ymbk:=Eval vm_compute in match prefix_target hot[]Ymbj with Some p=>p|_=>panLang.Skip end.
Definition Ymbl:=match Ymbk with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]Ymbl with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start(Ydn false)s ->heap_at s h ->evaluate(Ydn false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yn t ptr/\ w2n h+6344<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydn false)s t h ret Ymbg ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(e0&f0&p0&R0&H0&L0&E0&G0).
destruct(Ymbe _ _ e0 f0 Ymbh ret p0(path_mapped _ _ _ _ M R0)H0 R0 E0)as(e1&f1&p1&R1&H1&L1&E1&G1).
destruct(next_hot start M B U P Ymbh e1 f1 p1 ret Ymbi ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl R1 H1 E1)as(e2&f2&p2&R2&H2&L2&E2&G2).
destruct(Ymbf _ _ e2 f2 Ymbj ret p2(path_mapped _ _ _ _ M R2)H2 R2 E2)as(e3&f3&p3&R3&H3&L3&E3&G3).
destruct(next_hot start M B U P Ymbj e3 f3 p3 ret Ymbk ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl R3 H3 E3)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YlWR _ _ a ta(strlit "aa")20 24 32 Ymbl ret ha ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P Ymbl b tb hb ret key_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YlWR _ _ c tc(strlit "ak")52 56 8 key_rest ret hc ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yh2 key_rest d td(w2n hd)ret(YJ _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yn;rewrite G0,G1,G2,G3,Ga,Gb,Gc,Gd;exact Ptr|].
change(Yau 24 32)with 4248 in Lb;change(Yau 56 8)with 1720 in Ld;lia.
Qed.
End Qej6.
Module Qej7.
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
Import QN QT QQ QaP Qad Qae QJ QY QG Qbk QaT QaD QkC QbY Qak Qoy Qac Qar QdJO QaEx Qh5 Qaz Qap Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJP Qej6 QDx.
Definition Ymbm:=28344.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start Yaf s ->mapped s ->YaI s h fp sp ->YbA h fp sp ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+Ymbm<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc4.fresh_tx_call(Ydn false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Qc4.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Ydi s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVq in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVr en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVg fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold Ymbm;lia].
Qed.
Definition row_bytes:=28744.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YdI st ->evaluate(YdI,st)=(None,u) ->sourceBase<=YSR st/\YSR st+row_bytes<=YSR u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVp start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(YaB YE YdI st)as(k&W).
destruct(YaiF st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
assert(Pd:YaI decode h fp sp)by(unfold YaI;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(YcqC decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkVf start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVs _ _ Ph),(YkVs _ _ Hu);split;[exact Low|change(w2n h1+28344<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSR s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSR s ->YSR s+row_bytes<=YSR u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSR u)1 28744)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qej7.
Module Qej8.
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
Import QN QT QQ QaP Qad QJ QG QaT QkC QbY QaEx Qh5 Qap Qab Qai QkH.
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
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy QVt QdJ4 QdJ5 Qgf QaR QbZ QdJP Qc6 QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdl1 QdJP Qdkx Qej7 Qdo5 QdoG QdoA.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,Ylad start s ->I s 400000000) /\ (forall s t fuel,Ylad start s ->I s fuel ->reached QG.entry_call start YdI(dec_clock s) ->evaluate(YdI,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8171+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ybv C QG.entry_call start YdI flat -> (forall s u,reached QG.entry_call start YdI s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->Yd8 C s YdI(fixed+rate*u)) ->live_debits start debit ->Ybv C QG.entry_call start Yet(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlaU C QG.entry_call start tx_guard YdI(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YE5 YdI eq_refl _ _ Step).
- pose proof(Ylam _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YE(While tx_guard YdI))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YE(While tx_guard YdI))with 4 in X.
destruct(YlWV input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8171).
{ unfold heap_rank,row_bytes;rewrite(YkVs s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28744);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End Qej8.
Module Qej9.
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
Import QN QT QQ QaP QJ QG QaT Qaw QkC QbY Qb7 QcE QaEx Qh5 Qab.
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
Import QN QT QG QQ QJ Qaw QcE Qb7 Qe4 QiD Qfy QcK QcL Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcE Qb7 Qe4 QiD Qfy QcK QcL QVt QdJ4 QdJ5 Qdk Qgf QaR QbZ QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdo5 Qej8 QcK QcL Qdk Qaw QcE Qb7.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdI s ->evaluate(YdI,s)=(None,t) ->mapped s ->has_heap s ->Yd8 C s YdI b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>Ybv C QG.entry_call(set_clock k s0)YdI flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=>Ybv C QG.entry_call(set_clock k s0)Yet(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6(set_clock k s0)M Base(Yf7 _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdI,s)=(None,t))D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qej9.
Module QejA.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qkw Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QdkK.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QejA.
Module QejB.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Open Scope N_scope.
Import QJ.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QpY QdX Qga QcM.
Import words.
Import QGs QIH QcK QcL QtB QdNf Quf QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import QdkG.
Import Qrk QdkK.
Local Opaque grow YhZ YbW known YeL.
Import QMY.
Lemma leaf_given {F} root(start:state 64 F):Ya0 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya0 root start)trie_given).
{ constructor;[refine(YdM _ _ "trie_lookup" _ _ _(Ydy _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y0Y root start trie_given(YDW trie_given)(strlit "ws_account_leaf") (YMD root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya0 root start)extras ->Ycf lean_rate root start(strlit "ws_get_account_optional",([top],fast_price)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yh9 root start fast_extras(fast_rows root start)) (YiU root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import QejA QdyV.
Theorem quick_given quick_price(checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true):YjS Ye6 ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybk _ _ _(Yad _ _ G(Yad _ _ YvO QdkH.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya0 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykkn YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges quick_price Gm _(Yel _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ymm;[exact(Yh9 _ _ _ Gm)|apply YiU|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QejB.
Module QejC.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QxM QJ QBi.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX Qlx QdX Qga QcM.
Import words.
Import QGs QIH Qtk QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QdkK.
Local Opaque grow YhZ YbW known YeL.
Import QMY QejB.
Import ListNotations.
Definition better:=(strlit "decode_account_from_leaf",QdZ9.leaf_cost)::List.app Ykz[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",QdYQ.leaf_steps)].
Definition better_fee:=Eval vm_compute in match grow lean_rate(known(YbW better)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Print better_fee.
Lemma better_ok:grow lean_rate(known(YbW better)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)=Some better_fee.
Proof. vm_cast_no_check(eq_refl(Some better_fee)). Qed.
Lemma better_entry {F} root(start:state 64 F):List.Forall(Ya0 root start)extras ->Ycf lean_rate root start(strlit "ws_get_account_optional",([top],better_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
assert(B:List.Forall(Ya0 root start)better).
{ unfold extras in G;apply List.Forall_app in G as[M0 E0].
unfold better;constructor.
{ refine(YdM _ _ "decode_account_from_leaf" _ _ _(Ydy _ _ _ _(QdZ9.account_price(F:=F))));vm_compute;reflexivity. }
apply List.Forall_app;split;[exact M0|].
constructor;[exact(List.Forall_inv E0)|]. constructor;[|constructor].
refine(YdM root start "ws_account_leaf" _ QdYQ.leaf_steps _(Ydy _ _ _ _(QdYQ.Y5W F)));vm_compute;reflexivity. }
exact(grow_ok lean_rate _ _ root start(Yh9 root start better B) (YiU root start)100%nat _[]_ s better_ok R M H(knows_none F s)).
Qed.
End QejC.
Module QejD.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QxM QJ QBi.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QdX Qga QcM.
Import words.
Import QGs QIH QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QdkK.
Local Opaque grow YhZ YbW known YeL.
Import QMY.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=YeL lean_rate(known(YbW extras)sharp_rows)Yez 200 base_names[(strlit "htab_set",([top;top;top],QdVI.YLk));(strlit "get_code",([top;top],QdoO.code_price));(strlit "ws_get_account_optional",([top],QejC.better_fee))].
Definition base_walk:=walk lean_rate(known(YbW extras)sharp_rows)Yez base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk Qdx2.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk Qdx2.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in Qdx2.YlnY+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in Qdx2.YlnZ+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(YbW extras)sharp_rows)Yez auth_rates 200[].
Import QcM QdhE QkI.
Definition auth_byte:N:=2000000000000.
Lemma tail_checked:base_walk Qdx2.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk Qdx2.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QGY.YwD YRc Qdx2.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaN YRc(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End QejD.
Module QejE.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ QY.
Open Scope N_scope.
Import QJ QY QBi.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QcK QcL Qtk QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QdkK.
Local Opaque grow YhZ YbW known YeL.
Import QMY QejB.
Import ListNotations.
Import QcM Qkw Qtg QdU8 QdhE QdYM QdhD Qyz QkI QejD Qega Qegb Qegn Qego.
  Local Opaque capped_rate.
Definition capped_flat:N:=Eval vm_compute in match capped_rate auth_walk auth_byte YRc YlyF with Some n=>n|None=>0 end.
Print capped_flat.
Lemma capped_checked:YdY(capped_rate auth_walk auth_byte YRc YlyF)capped_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem capped_delegation:Ykhw ->covered_starts(fun _ _ s0 k=>Ybv auth_byte QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)capped_flat).
Proof.
pose proof capped_checked as Q;intro O;refine(Ybk _ _ _(Yad _ _ Ylz1(Yad _ _ O Yl5g)));intros input ctxt s0 k(Count&G&Clear)s At.
assert(Gm:List.Forall(Ya0(Yh guestFn_set_delegation)s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(Ya0(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:YhX(Yh guestFn_set_delegation)s(YaN YRc)).
{ refine(QkI.put_given _ _ _(strlit "recover_authority",YlCb) (Ykf8 _ _ _(YEk(Yh guestFn_set_delegation)s Ykz Gm))_).
refine(YdM _ _ "recover_authority" _ _ _(Ydy _ _ _ _(YlSJ _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(Ycf lean_rate(Yh guestFn_set_delegation)s)base_rates).
{ unfold base_rates;apply Ymm;[exact(Yh9 _ _ _ Ge)|apply YiU|].
constructor.
- intros ps body sh D sx vs Re M H _ _ _.
assert(E:body=Yh guestFn_htab_set)by exact(f_equal body_of(eq_trans(eq_sym D)QdXZ.set_declared)). subst body.
exact(YrG lean_rate _ _(Yh guestFn_htab_set)_ ltac:(vm_compute;reflexivity)(Ydy _ _ _ _(QdVI.YUT _))sx Re M H).
- constructor;[|constructor;[exact(QejC.better_entry _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(YrG lean_rate _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Ydy _ _ _ _ QdoO.code_budget)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Ybv lean_rate(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(QiX.walk_ok lean_rate _ Yez _ _ _(Yh9 _ _ _ Ge) (YiU _ _)Rb 200%nat p[]n z W Re M H(Qfb.knows_none _ z)). }
assert(Rs:List.Forall(Ycf lean_rate(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(Qdx2.Ylnb lean_rate _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(Qdx2.Ylnc lean_rate _ _ account_price _ _ _(QGY.Y4m _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
refine(capped_rate_ok auth_walk(Yh guestFn_set_delegation)s auth_byte YRc YlyF _ _ _ _(Yel _ _ Q)s(reached_root _ _)).
- exact Env.
- intros p n W z Re M H;unfold auth_walk in W;exact(QiX.walk_ok lean_rate _ Yez _ _ _(Yh9 _ _ _ Ge) (YiU _ _)Rs 200%nat p[]n z W Re M H(Qfb.knows_none _ z)).
- intros z w Rz Rd;exact(Count z w(reached_trans _ _ _ _ _ _ At Rz)Rd).
Qed.
End QejE.
Module QejF.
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
Import QT QN Qa1 Qam Qj4 QbL QcG QZ QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QAb QdC Qf6 Qab QCj QaMR QJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qam Qa1 QT QJ Qab QN QdA.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QZ QT Qab QN.
Import Qam SiteTracker QjN Qav Qkm Qaq QdC QJ Qa6 QvP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm Qaq QJ Qaf.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qav QdC Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QZ QT QKZ Qao QJ Qab QN QG Qqf QGf QJM Qcf QcF Qxj Qaf Qaq QjN Qkm Qam.
Import SiteTracker Qpf QbM.
Import QvP QKI QKO QgO Qh6.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav QdC Qaf Qaq QJ QN QBw Qa2j QacV.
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
Import QT QN Qa1 Qam Qj4 QbL QcG QZ QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QAb QdC Qf6 Qab QCj QJ.
Import Qdhr Q3l QcR QjS QvP QBw SiteTracker.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Definition Ymbn(p:prog 64):bool:=match p with panLang.Return(panLang.Const w)=>bool_decide(w=n2w 1)|_=>false end.
  Fixpoint gives f(p:prog 64):bool:=negb(hasc f p) ||match p with|Seq a b=>negb(hasc f a) &&gives f b||negb(hasc f b) &&(gives f a||falls_through a&&Ymbn b) |If _ a b=>gives f a&&gives f b|Dec _ _ _ q=>gives f q|DecCall _ _ g _ q=>negb(bool_decide(g=f)) &&gives f q|_=>false end.
Definition Ymbo(r:option(result 64)):Prop:=match r with None=>False|Some(panSem.Return v)=>v=ValWord(n2w 1)|_=>True end.
Lemma Ymbp p:Ymbn p=true ->forall {F}(s t:state 64 F)r,evaluate(p,s)=(r,t) ->Ymbo r.
Proof.
intros O F s t r E;destruct p;try discriminate O;cbn[Ymbn]in O;destruct e;try discriminate O;apply bool_decide_spec in O;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;[reflexivity|exact Logic.I].
Qed.
Theorem Ymbq f p:gives f p=true ->forall {F}(s t x:state 64 F)c args r,lreach p s c x ->YN c f args ->evaluate(p,s)=(r,t) ->Ymbo r.
Proof.
induction p;intros Ok F sa ta xa ca aa rr L Here E; (cbn[gives]in Ok;lazymatch type of L with lreach ?q _ _ _=>destruct(hasc f q)eqn:Has end;[cbn[negb orb]in Ok|exfalso;exact(YfU _ _ _ _ _ _ L Here Has)]);try discriminate Ok;destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
 
- contradiction Here.
- inversion Step;subst;clear Step.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
lazymatch goal with V:eval ?z _=Some ?v|- _=>rewrite V in E end.
rewrite(proj2(bool_decide_spec _))in E by(symmetry;reflexivity||reflexivity).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
 
- contradiction Here.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
apply orb_true_iff in Ok as[Ok|Ok];apply andb_true_iff in Ok as[O1 O2];apply negb_true_iff in O1.
+inversion Step;subst;[no_such|].
lazymatch goal with V:evaluate(_,_)=(None,_) |- _=>rewrite V in E end.
exact(IHp2 O2 _ _ _ _ _ _ _ In Here E).
+inversion Step;subst;[|no_such].
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end.
apply orb_true_iff in O2 as[O2|O2].
*pose proof(IHp1 O2 _ _ _ _ _ _ _ In Here Run)as Q;destruct r1 as[r1|];[injection E as<- <-;exact Q|contradiction Q].
*apply andb_true_iff in O2 as[O2 O3];pose proof(YiD _ O2 _ _ _ Run)as Q.
destruct r1 as[r1|];[injection E as<- <-;destruct r1;try exact Logic.I;contradiction Q|exact(Ymbp _ O3 _ _ _ E)].
 
- contradiction Here.
- apply andb_true_iff in Ok as[O1 O2].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
inversion Step;subst;lazymatch goal with V:eval ?s1 _=Some _|- _=>rewrite V in E end.
cbv beta iota delta[ValWord]in E;destruct(negb _);[exact(IHp1 O1 _ _ _ _ _ _ _ In Here E)|exact(IHp2 O2 _ _ _ _ _ _ _ In Here E)].
 
- cbn[YN]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;discriminate Ok.
- inversion Step;subst;clear Step;apply andb_true_iff in Ok as[_ Ok].
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call _ ?g _ _ _ _|- _=>destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- <-;exact Logic.I]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
Qed.
Example prologue_gives:gives(strlit "run_precompile")prologue=true.
Proof. vm_compute;reflexivity. Qed.
  Local Abbreviation Yh3:=(Yh guestFn_frame_start).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Definition Ymbr(p:prog 64):bool:=match p with Seq(If(Cmp _(Var Local i)_)_ _)_=>bool_decide(i=strlit "idx") &&hasc(strlit "pre_ecrecover")p|_=>false end.
Definition Ymbs:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition no_run f:=negb(in_list Ymbs f).
Example run_closed:forallb(YaF Ymbr no_run)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_single:Ymbr run_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma to_run names root {F}(s u:state 64 F):code s=Yi ->excludes_site Ymbr(fun f=>named names f||no_run f)root=true ->reached root s run_body u ->exists f c x args b ls rt,named names f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\reached b(set_locals ls(dec_clock x))run_body u.
Proof. intros C O R;exact(YjR Ymbr(named names)no_run run_closed root s _ u C O R start_single). Qed.
Lemma Ymbt a f:named[a]f=true ->f=a.
Proof. unfold named;cbn[existsb];intro N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;auto. Qed.
Definition opened {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))(set_var(strlit "err")(ValWord(n2w 0))s).
Theorem Ymbu {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yj entry=Yj s/\code entry=Yi/\ (exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))) /\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yj before=Yj z) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yj handler=Yj z/\code handler=Yi/\evaluate(Y2T,handler)=(None,before))) /\ evaluate(Y6R,before)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool eqn:Sh in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))).
{ do 2 eexists;split;[exists[];split;[reflexivity|split;[unfold lookup_code;change(code(opened s))with(code s);rewrite C,Fn;rewrite Sh;reflexivity|exact Tick]]|reflexivity]. }
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y2T in B2 end.
destruct(evaluate(Y2T,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiD Y2T eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Theorem Ymbv {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YUc t \/exists en z,(exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\en=set_locals ls(dec_clock(opened s))) /\ Yj en=Yj s/\ evaluate(prologue,en)=(Some(panSem.Return(ValWord(n2w 0))),z) /\Yj t=Yj z.
Proof.
intros C E;destruct(Ymbu _ _ _ C E)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
destruct(Yf9Z before last ret Tail)as[Stop|(Done&SameTail)].
- left;change(YUc(Yj t));rewrite End;exact Stop.
- destruct Path as[(v&B&Local&Same)|(err&handler&B&Loc&H&Ch&Catch)].
+right;rewrite Done in Local;injection Local as<-;exists en,z;exact(conj Inside(conj Entry(conj B(eq_trans End(eq_trans SameTail Same))))).
+left;destruct(Yie handler before err Ch Loc Catch)as(word&ls&u&rv&_&_&Hand&Res).
change(YUc(Yj t));rewrite End,SameTail,Res;exact(Yahr _ _ _ Hand).
Qed.
Lemma Ymbw {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YN c(strlit "frame_prologue")args ->x=opened s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(YmH _ _ _ _ _ _ _ L)as[(-> &_)|(v&Ev&_&L1)];[contradiction Here|].
destruct(YmH _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&Ev1&_&L2)];[contradiction Here|].
destruct(YeE _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YZJ _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- cbn[eval]in Ev,Ev1;injection Ev as<-;injection Ev1 as<-;split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(YfU _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
Theorem Ymbx {F}(s t u:state 64 F)ret:code s=Yi ->reached Yh3 s run_body u ->evaluate(Yh3,s)=(Some(panSem.Return ret),t) ->YUc t.
Proof.
intros C R E;destruct(Ymbv s t ret C E)as[Stop|(en&z& (l0&r0&Ent& ->) &Same&Run&_)];[exact Stop|exfalso].
destruct(to_run[strlit "frame_prologue"]Yh3 s u C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymbt in N;subst f.
pose proof(YJ _ _ C _ _(Yaa _ _ _ _ L))as Cx.
assert(b=prologue)as ->by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(Ymbw _ _ _ _ L Here)as(-> & ->).
assert(l0=ls)as ->.
{ destruct Ent as(v1&A1&K1&_),En as(v2&A2&K2&_);rewrite A1 in A2;injection A2 as<-;rewrite K1 in K2;injection K2 as<- _;reflexivity. }
destruct(to_run[strlit "run_precompile"]prologue _ u(Cx:code(set_locals ls(dec_clock(opened s)))=Yi)ltac:(vm_compute;reflexivity)In)as(f&c2&x2&a2&b2&l2&r2&N&L2&Here2&_&_).
apply Ymbt in N;subst f.
pose proof(Ymbq _ _ prologue_gives _ _ _ _ _ _ L2 Here2 Run)as Bad;cbn[Ymbo]in Bad;injection Bad as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Lemma Ymby {F}(s:state 64 F):YUc s ->YmL s.
Proof.
unfold YUc,YmL,Ybb,YfH,Yl;cbn[eval extra.OPT_MMAP].
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate.
intro E;exists rec;split;[reflexivity|].
cbn in E;destruct(classical_dec _)in E;[|discriminate E].
destruct(memory s _)as[w]eqn:M in E;injection E as ->;first[exact M|rewrite<-M;f_equal;unfold word_add;reflexivity].
Qed.
End QejF.
Module QejG.
Import byte.
Import Qaj QlN QD5 Qqd QpN Qdu Qav QaW Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QZ QT QKZ Qao QQ QJ Qab QY QN QG Qqf QGf QJM Qcf QcF Qxj QjN Qkm.
Import SiteTracker Qpf QbM.
Import QvP QKI QKO QgO Qh6.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaj QJ QN QBw Qa2j QacV Qbp QbH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm QJ Qaj.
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
Import Qau Qa8 QZ QaP QaM QY QJ Qab QQ Qxb Qiz.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtu Qms QzX QL1 QaW QSO QuD QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QZ QaM QcO QJ Qab Qtu Q7K QIg QCd QuD QuC Qfa.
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
Import Qbs QaP QdB QG QaT Qau Qas QZ Qab ProtectedGlobal Qaj QaM QEm QHm Qiz SiteTracker QbL Qdc QqP Qxb QlD QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QaA QavN Qava Qa8 Qhx Qc7 QbH Qbp Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import Qav QaX Q4l QVe Qb11 QaW QdOj QdOk QdOi QdOn QdOm QkI Qgf QbY QdPQ QdSU QT QQ QN QbZ QJ QY Qe7 QcM QfH QdPD Qi2.
Import QdbH QdVx QJc QdaY QdaZ Qcd QaH Qfv QN QehA.
Import panSem.
Import QehB Qej0 QejF QjS SiteTracker QvP QBw Qa4 FrameIterationWork QdMy.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
Definition skip_row:mlstring*N:=(strlit "run_precompile",0).
Definition lean_quote base seed:=match way_rows(Yi3(skip_row::base))seed[strlit "frame_prologue";strlit "frame_start"]with|Some l=>Ylzb(Yi3(skip_row::base))l start_call|None=>None end.
Definition tail_quote base n:=Ylzb(Yi3 base) [(strlit "run_frames",n)]YpM.
Definition most(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Lemma most_some a b n:most a b=Some n ->exists x y,a=Some x/\b=Some y/\n=N.max x y.
Proof. destruct a,b;try discriminate;intros[= <-];eauto. Qed.
Definition split_quote base seed terminal:=plus(Some 1) (most(plus(Ylzh base seed) (tail_quote base(YmbY terminal))) (plus(lean_quote base seed) (Ylzb(Yi3 base)seed YpM))).
  Definition driver_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "go") &&hasc(strlit "frame_epilogue")p|_=>false end.
Definition driver_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_frames"].
Definition no_driver f:=negb(in_list driver_users f).
Example driver_closed:forallb(YaF driver_mark no_driver)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example driver_inside:match driver with Dec _ _ _ p=>excludes_site driver_mark no_driver p|_=>false end=true/\driver_mark driver=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma driver_once {F}(s e:state 64 F):code s=Yi ->reached driver s driver e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(proj1 driver_inside)as In;pose proof(proj2 driver_inside)as Mk;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct driver eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaU driver_mark no_driver driver_closed _ _ _ _ Cu In Tail)as Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma tail_entry {F}(u e:state 64 F):code u=Yi ->reached YpM u driver e ->Yx e=Yx u.
Proof.
intros C R;destruct(YjR driver_mark(named[strlit "run_frames"])no_driver driver_closed YpM u _ e C ltac:(vm_compute;reflexivity)R(proj2 driver_inside))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymbt in N;subst f.
assert(x=u)as ->.
{ change(lreach(Seq drive(panLang.Return(loc "child")))u c x)in L.
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[Way|(z&_&Bad)]];[contradiction Here| |exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl)].
refine(proj2(plain_call _ _ _ _ _ _ _ Way));exact Logic.I. }
assert(b=driver)as ->by(rewrite(Qcf.entry_body u _ _ _ _ _ C En);reflexivity).
pose proof(driver_once(set_locals ls(dec_clock u))e C In)as ->;reflexivity.
Qed.
Lemma done_frame {F}(s t:state 64 F):Yx t=Yx s ->YmL s ->YmL t.
Proof. intros Eq(rec&G&K);pose proof(f_equal fst Eq)as M;pose proof(f_equal snd Eq)as Gl;change(memory t=memory s)in M;change(globals t=globals s)in Gl;exists rec;unfold Yl in*;rewrite M,Gl;auto. Qed.
Theorem call_stops {F}(s u e:state 64 F):code s=Yi ->reached start_call s run_body e ->evaluate(start_call,s)=(None,u) ->YmL u.
Proof.
intros C R E.
destruct(to_run[strlit "frame_start"]start_call s e C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymbt in N;subst f.
assert(Q:c=start_call/\x=s)by(refine(plain_call _ _ _ _ _ _ _ L);exact Logic.I);destruct Q as(-> & ->).
assert(b=Yh3)as ->by(rewrite(Qcf.entry_body s _ _ _ _ _ C En);reflexivity).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&l1&sh&ret&z&Args&Look&Body&_& ->).
injection Args as<-.
destruct Here as(_&Ar);cbn in Ar;subst args;destruct En as(v2&A2&K2&_);injection A2 as<-.
rewrite K2 in Look;injection Look as<- <- <-.
pose proof(Ymbx _ _ _ _(C:code(set_locals ls(dec_clock s))=Yi)In Body)as Stop.
exact(done_frame z _ eq_refl(Ymby z Stop)).
Qed.
Section Row.
Context {F:Type}(C:N).
Local Opaque exit_price YIC Ybp Yi3.
Theorem split_launch base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->YmbW start0 ->Ybv C root x YR terminal ->reached root x Yce s ->mapped s ->has_heap s ->List.Forall(Ya0 root x)base ->Ycq C root x(Ybp seed) -> (forall en,reached Yce s(Yh guestFn_frame_start)en ->Yj en=Yj s ->QdaY.pairs_ok(Yh guestFn_frame_start)en) ->split_quote base seed terminal=Some b ->Yd8 C s Yce b.
Proof.
intros Top Once Dear Rs Ms Hs G R Pairs Qb.
pose proof(YAO root x base G)as E.
unfold split_quote in Qb;apply YgJ in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply YgJ in Q1 as(f&d&Qf&Qd& ->);apply YgJ in Q2 as(l&w&Ql&Qw& ->).
change Yce with(Seq start_call YpM)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->Yd8 C s(Seq start_call YpM)n ->Yd8 C s(Seq start_call YpM)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(Ylzo C s start_call YpM f d Ms Hs _ _).
+assert(Gs:List.Forall(Ya0 start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(Ylzn _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(Qefo.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs Pairs u Hu)r t k). }
pose proof(YAO _ _ _ Gs)as Es.
unfold Ylzh in Qf;destruct(way_rows _ seed Ylzc)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(Ylzk C start_call s _ Ylzc Es seed l1(Ylzm C _ _ _ _ _ As R)Q3)as Rl.
exact(Ylzl C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x YpM u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(Ya0 YpM u)base)by exact(Ylzn _ _ _ _ _ Au G).
refine(Ylzl C YpM u _[(strlit "run_frames",YmbY terminal)]YpM d(YAO _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(YzH C YpM u[] (strlit "run_frames") (YmbY terminal) (YkuG _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(YmbZ C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(Ylzo C s start_call YpM l w Ms Hs _ _).
+assert(Gs:List.Forall(Ya0 start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(Ylzn _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(YAO _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(Ylzk C start_call s _ _ Es seed l1(Ylzm C _ _ _ _ _ As R)Q3)as Rl.
exact(Ylzl C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YpM u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(Ylzl C root x _ seed YpM w E R Qw u Au Mu Hu).
Qed.
Theorem split_row base seed terminal a b n root start0(x:state 64 F):reached QG.entry_call start0 root x ->YmbW start0 ->Ybv C root x YR terminal ->panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(YeM p QG.entry_call) \/p q=false) ->List.Forall(Ya0 root x)base ->Ycq C root x(Ybp seed) -> (forall p,reached root x preparation p ->YbY preparation p(Yh guestFn_state_restore)QIb.YIj) -> (forall s en,reached root x Yce s ->reached Yce s(Yh guestFn_frame_start)en ->Yj en=Yj s ->QdaY.pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->split_quote base seed terminal=Some b ->Ylzj a b base seed=Some n ->Ybv C root x Yco n.
Proof.
intros Top Once Dear C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YAO root x base G)as E.
refine(QdkX.deep_quote_ok YlzZ _ _ _(Ybp seed)400%nat C root x(YS7 root x[] (Yi3 base)E(List.Forall_nil _))E R _ Yco n Q).
intros p Mk s Rs Ms Hs;destruct Ylza as(S1&S2&N1&Y1);unfold YlzZ in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(Ya0 preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(Ylzn _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(Ylzl C preparation s _(Ylzd seed)preparation a(YAO _ _ _ Gs) (fun f ps p sh n D Q=>Ylzm C _ _ _ _ _ Rs R f ps p sh n D(Ylzg seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
exact(split_launch base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R(fun en=>Pairs s en Rs)Qb).
Qed.
End Row.
End QejG.
Module QejH.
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
Import Qxw Qbgh QzT QbjD Qas Qcu Qao Qa3 QbjR QY Qbs Qui QlD Qv8 QHR Qab QT QQ QJ QcQH QcQG QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQI QcQG QN QG QaT.
Import words alignment.
Import QcQH QT Qcu Qao QQ QJ QcQG QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit QN QT QJ QaM Qc7 QQ QY QaX QG Qhf QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT Qao QG Qa8 Qau Qba9 QY.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QT Q7S Qcu Qao QQ QJ Qab QcWi QN QG Qa3 Qbs QY QjN Qcoo Qcom.
Import SiteTracker QbRC Qxw QcQG.
Import Qcom QbAU QaO QaP Qao QRo Q4E QFg QeL QsL Qab.
Import QPP Qh8 QzF Qui QdKk Qbz Qa4 QaR QaH Qbq.
Import Qgf QN QT QJ QQ QjS Qap Qaz QY QbL Qfa Qtf Q8K SiteTracker FrameIterationWork Qb6.
Import QbM.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QG QT QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV.
Import words.
Import QvO Qzk Qap QJ QaR QfR Qih Qa3 Qa4.
Import QaH Qaz QbZ QQ FrameIterationWork QJN.
Import Qc6 QcM.
Import ListNotations.
Import QMR Qa3 QjS.
Import Qej0.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem Ymbz root x:YmbW start ->reached QG.entry_call start root x ->(forall d,reached root x YR d ->YmL d ->mapped d ->has_heap d ->Yd8 rate d YR terminal) ->forall head,reached root x driver head ->mapped head ->has_heap head ->YmL head ->Yd8 rate head driver(YmbY terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb9(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb9 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(Yd8 rate(Yc9 head)Yb9(8+terminal)).
assert(Site:reached root x Yb9(Yc9 head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Yc9 head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~YmD y ->has_heap y ->evaluate(Yb9,y)=(r,t) ->source_work YE Yb9 y=Some h ->h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(Ykfp y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:YmD s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
pose proof On as(v&G&NZ).
unfold Yb9 in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE YR(dec_clock s))as[j J].
assert(Inside:reached root x YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside(YdDw head(dec_clock s)eq_refl Done)Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaR,J in W;change(YE(While Yar YR))with 4 in W.
destruct(YaB YE Yb9 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai6 _ _ _ B)].
change(While Yar YR)with Yb9 in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k.
pose proof(Once head u(reached_trans _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End QejH.
Module QejI.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QT QIV QD4 QIQ QKZ Qao QQ QxL QJ Qab QzS QY QN QG QFH QGf QJM QcF Qxj QDr QjN Qkm.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QKI QKO Qh6.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QBw Qa2j QacV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm QJ.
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
Import Qau Qa8 QaP QaM QY QJ Qab QQ Qxb Qiz QzM.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qu8 Qnq QIw QW2 QL1 Qcrd QH7 QVP Qcrb QDo QM7 QPM Qcro Qcrn QSO Qcsi Qcsc QuD QF1 QAm QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QaM QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qcv8 Qcv9 QAK QH7 QUU Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QuC QF1 QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import Qbs QaP QdB QG QaT Qau Qas Qab ProtectedGlobal QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QdDV Qd9B QdDW QdPP QdOj QdOk QdOi QdOn QdOm QkI Qgf QdPK QbY QdPQ QdSU QT QQ QN QbZ QJ QY Qe7 QcM QfH QdPD Qi2 Qap.
Import QdbH QdVx QJc QdaY QdaZ Qcd QaH Qfv QN.
Import panSem.
Import QehB Qej0 QejF QjS SiteTracker QBw Qa4 FrameIterationWork QdMy.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import QejG QejH.
  Definition Ymc0 base seed:=match way_rows(Yi3 base)seed Ylzc with Some l=>Ylzb(Yi3 base)l start_call|None=>None end.
Definition system_quote base seed terminal:=plus(Some 1) (most(plus(Ymc0 base seed) (tail_quote base(YmbY terminal))) (plus(lean_quote base seed) (Ylzb(Yi3 base)seed YpM))).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
Section Launch.
Context {F:Type} (C:N).
Local Opaque exit_price YIC Ybp Yi3.
Theorem Ymc1 base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->YmbW start0 -> (forall d,reached root x YR d ->YmL d ->mapped d ->has_heap d ->Yd8 C d YR terminal) ->reached root x Yce s ->mapped s ->has_heap s ->List.Forall(Ya0 root x)base ->Ycq C root x(Ybp seed) ->system_quote base seed terminal=Some b ->Yd8 C s Yce b.
Proof.
intros Top Once Dear Rs Ms Hs G R Qb.
pose proof(YAO root x base G)as E.
unfold system_quote in Qb;apply YgJ in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply YgJ in Q1 as(f&d&Qf&Qd& ->);apply YgJ in Q2 as(l&w&Ql&Qw& ->).
change Yce with(Seq start_call YpM)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->Yd8 C s(Seq start_call YpM)n ->Yd8 C s(Seq start_call YpM)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(Ylzo C s start_call YpM f d Ms Hs _ _).
+pose proof(Ylzn _ _ _ _ _ As G)as Gs.
pose proof(YAO _ _ _ Gs)as Es.
unfold Ymc0 in Qf;destruct(way_rows _ seed Ylzc)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(Ylzk C start_call s _ Ylzc Es seed l1(Ylzm C _ _ _ _ _ As R)Q3)as Rl.
exact(Ylzl C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x YpM u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(Ya0 YpM u)base)by exact(Ylzn _ _ _ _ _ Au G).
refine(Ylzl C YpM u _[(strlit "run_frames",YmbY terminal)]YpM d(YAO _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(YzH C YpM u[] (strlit "run_frames") (YmbY terminal) (YkuG _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(Ymbz C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(Ylzo C s start_call YpM l w Ms Hs _ _).
+assert(Gs:List.Forall(Ya0 start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(Ylzn _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(YAO _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(Ylzk C start_call s _ _ Es seed l1(Ylzm C _ _ _ _ _ As R)Q3)as Rl.
exact(Ylzl C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YpM u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(Ylzl C root x _ seed YpM w E R Qw u Au Mu Hu).
Qed.
End Launch.
  Section Spine.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint way_spine(d:nat) (p:prog 64):option outs:=match d with|O=>Some(Some charge,charge) |S i=>match p with|Seq a b=>lift2 YlJl(exit_quote plain prices rate a) (way_spine i b) |Dec _ _ _ b=>option_map(YlJi(YE p)) (way_spine i b) |DecCall _ _ f _ b=>match YkVQ prices rate f with Some n=>option_map(YlJi(YE p+n)) (way_spine i b)|None=>None end|_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNS:forall p n,plain p=Some n ->YbY root start p n.
Hypothesis YIK:YhX root start prices.
Hypothesis rate_ok:Ycq C root start rate.
Theorem Ymc2 d:forall p o,way_spine d p=Some o ->Ybv C root start(QehC.stop_at d p)charge ->YLg C root start p o.
Proof.
induction d as[|i IH];intros p o Q Tail.
{ injection Q as<-;exact(YlJq C _ _ _ _ Tail). }
destruct p;cbn[way_spine]in Q;try discriminate Q;cbn[QehC.stop_at]in Tail.
- destruct(way_spine i p)as[a|]eqn:Qa;[|discriminate Q];injection Q as<-;exact(YlJx C _ _ _ _ _ _ _(IH _ _ Qa Tail)).
- destruct(exit_quote _ _ _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(way_spine i p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YlJs C _ _ _ _ _ _(YlK4 plain prices rate C root start YNS YIK rate_ok _ _ Qa) (IH _ _ Qb Tail)).
- destruct(YkVQ prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(way_spine i p)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YlJy C _ _ _ _ _ _ _ _ _(YZr C prices rate root start YIK rate_ok _ _ Qa) (IH _ _ Qb Tail)).
Qed.
End Spine.
Example launch_depth:QehC.stop_at 10%nat Yco=Yce.
Proof. reflexivity. Qed.
Definition Ymc3 base seed terminal:option N:=match system_quote base seed terminal with|Some b=>option_map worst(way_spine b(YIC[] (Yi3 base)) (Yi3 base) (Ybp seed)10%nat Yco)|None=>None end.
Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YIC Ybp Yi3 exit_quote system_quote.
Theorem Ymc4 base seed terminal n root start0(x:state 64 F):reached QG.entry_call start0 root x ->YmbW start0 -> (forall d,reached root x YR d ->YmL d ->mapped d ->has_heap d ->Yd8 C d YR terminal) ->List.Forall(Ya0 root x)base ->Ycq C root x(Ybp seed) ->Ymc3 base seed terminal=Some n ->Ybv C root x Yco n.
Proof.
intros Top Once Dear G R Q;unfold Ymc3 in Q.
destruct(system_quote base seed terminal)as[b|]eqn:Qb;[|discriminate Q].
destruct(way_spine _ _ _ _ _ _)as[o|]eqn:Qo;[|discriminate Q];injection Q as<-.
pose proof(YAO root x base G)as E.
refine(YlJp C root x Yco o(Ymc2 b _ _ _ C root x(YS7 root x[] (Yi3 base)E(List.Forall_nil _))E R 10%nat Yco o Qo _)).
rewrite launch_depth;intros s Rs Ms Hs;exact(Ymc1 C base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R Qb).
Qed.
End Row.
Check @Ymc4.
End QejI.
Module QejJ.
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
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import Qc6 QJ Qyd QfH.
Import QkI Qkw Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qam Qap Qaz QZ Qa6 QuX QbZ QcR Qab.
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
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import Qc6 QJ Qyd QfH.
Import QkI Qkw Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6 QcR Qua Qga QuG QLX QLL QFd Qtg QMr QMo Qtk QMs QMt QdkF.
Open Scope N_scope.
Import QdkL QjS.
Local Opaque evaluate Yi guestAst source_work normal_quote_using YbW YaN Ybo walk known Yez.
Open Scope N_scope.
  Definition stop_guard:=match YeC with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition stop_arm:prog 64:=match YeC with If _ a _=>a|_=>panLang.Skip end.
Definition step_arm:prog 64:=match YeC with If _ _ b=>b|_=>panLang.Skip end.
Lemma step_shape:YeC=If stop_guard stop_arm step_arm/\stop_arm=Assign Local(strlit "done") (panLang.Const(n2w 1)) /\ stop_guard=panLang.Cmp NotEqual(Ybb(strlit "cur_cont")32) (panLang.Const(n2w 0)).
Proof. repeat split;reflexivity. Qed.
Lemma done_guard {F} (s:state 64 F)v:YmL s ->eval(YaX s)stop_guard=Some v ->v=ValWord(n2w 1).
Proof.
intros(rec&Cur&Cell)V;rewrite(proj2(proj2 step_shape))in V.
assert(A:eval(YaX s)(YfH(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply YdJ;exact Cur).
assert(Ld:forall w,eval(YaX s)(Ybb(strlit "cur_cont")32)=Some w ->w=ValWord(n2w 1)).
{ intros w L;unfold Ybb in L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f]in L.
destruct(is_wf_shape _ _)in L;try discriminate L;destruct(classical_dec _)in L;try discriminate L.
injection L as<-;change(Val(Yl s rec 32)=ValWord(n2w 1));rewrite Cell;reflexivity. }
cbn[eval]in V;destruct(eval(YaX s)(Ybb(strlit "cur_cont")32))as[w|]eqn:L;[|discriminate V].
rewrite(Ld w eq_refl)in V;injection V as<-;reflexivity.
Qed.
Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. intro E;injection E;auto. Qed.
Lemma one_on:negb(bool_decide((n2w 1:word 64)=n2w 0))=true.
Proof. destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Z;[exfalso;apply bool_decide_spec in Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma select_steps:YE(If stop_guard stop_arm step_arm)+YE(Assign Local(strlit "done")(panLang.Const(n2w 1)))<=28.
Proof. vm_compute;discriminate. Qed.
Lemma set_room {F} (s:state 64 F)k v:room(set_var k v s)=room s/\(has_heap s ->has_heap(set_var k v s)).
Proof. split;[reflexivity|intro H;exact H]. Qed.
Lemma arm_paid {F} C(s:state 64 F):has_heap s ->Yd8 C s(Assign Local(strlit "done")(panLang.Const(n2w 1))) (YE(Assign Local(strlit "done")(panLang.Const(n2w 1)))).
Proof.
intros H r t k E Nt W;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite YaR in W;cbn[work_layer]in W;injection W as<-.
destruct(is_valid_value _ _ _)in E;injection E as<- <-.
- destruct(set_room s(strlit "done")(Val(panSem.Word(n2w 1))))as(R&K);split;[cbn[owed resumes];repeat match goal with|-context[room ?u]=>lazymatch u with s=>fail|_=>change(room u)with(room s)end end;lia|intros _;exact(K H)].
- split;[cbn[owed resumes];lia|discriminate].
Qed.
Lemma done_select {F} C(s:state 64 F):YmL s ->has_heap s ->Yd8 C(YaX s)YeC 28.
Proof.
intros D H r t k E Nt W;destruct step_shape as(Sh&Arm&_);rewrite Sh in E,W;pose proof select_steps as Few.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W.
destruct(eval(YaX s)stop_guard)as[v|]eqn:V.
- pose proof(done_guard s v D V)as Ev;subst v;cbn[ValWord]in E,W;rewrite one_on in E,W;cbn iota beta in E,W.
rewrite<-?YaR in W;rewrite Arm in E,W.
destruct(YaB YE(Assign Local(strlit "done")(panLang.Const(n2w 1)))(YaX s))as[j J];rewrite J in W.
rewrite Arm in Few;assert(Wk:YE(If stop_guard(Assign Local(strlit "done")(panLang.Const(n2w 1)))step_arm)+j=k)by exact(same_some _ _ W);clear W;subst k.
destruct(arm_paid C(YaX s)(proj2(set_room s(strlit "done")(ValWord(n2w 0)))H)_ _ _ E Nt J)as(X&Y).
split;[lia|exact Y].
- injection E as<- <-;injection W as<-;split;[cbn[owed resumes];lia|discriminate].
Qed.
Definition done_round:N:=Eval vm_compute in 28+revert_exit_flat.
Definition done_exit:N:=Eval vm_compute in 2+(1+done_round).
Print done_exit.
Definition done_rounds {F} C(start:state 64 F)b:=forall s,reached QG.entry_call start YR s ->YmL s ->mapped s ->has_heap s ->Yd8 C s YR b.
Theorem done_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->covered_starts(fun _ _ s0 k=>done_rounds lean_rate(set_clock k s0)done_exit).
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _ Given(Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ Q5C.hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At Dw M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq QdYD.witness_rate YR s(QfH.Ybp Q5C.hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
pose proof(YEk _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya0 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdM _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya0 YR s)new_given).
{ constructor;[|exact G].
refine(YdM _ _ "incorporate_child_on_success" YJq scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya0 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdM _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya0 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq YeC Ybo) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YeC Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+done_round)eq_refl _).
refine(YRG _ s 28 revert_exit_flat _(proj1 M)M H _ _ _ _).
- vm_compute;discriminate.
- vm_compute;discriminate.
- exact(done_select lean_rate s Dw H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QejJ.
Module QejK.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy Qew.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QdL QHs QBb Qgk Qem.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qfa QcO QN QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 Qkw Qdu QcM QfH Qua QpY.
Open Scope N_scope.
Import ListNotations.
Import QJc Qfa.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QfH QdkI QMR QdXW QdkR QdkQ QdkJ.
Import Quf QdkF QdkL.
Definition low_total:N:=Eval vm_compute in ledger_total 98 quick_price done_exit revert_exit YEc(YEc+98).
Theorem low_frames:YjS Ye6 ->Yx9 lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 quick_price done_exit revert_exit YEc(YEc+98)).
refine(system_rated_frames _ _ _ _ _ _(quick_given quick_price QdkQ.checked G)(revert_dear YvO G)(finished_dear YvO G));vm_compute;discriminate.
Qed.
End QejK.
Module QejL.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QxM QJ QBi.
Import QkI Qmi Qfb FrameIterationWork.
Import QiX Qlx QdX Qga QcM.
Import words.
Import QGs QIH QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QdkK.
Local Opaque grow YhZ YbW known YeL.
Import QMY.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=YeL lean_rate(known(YbW extras)sharp_rows)Yez 200 base_names[(strlit "htab_set",([top;top;top],QdVI.YLk));(strlit "get_code",([top;top],QdoO.code_price));(strlit "ws_get_account_optional",([top],fast_price))].
Definition base_walk:=walk lean_rate(known(YbW extras)sharp_rows)Yez base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk Qdx2.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk Qdx2.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in Qdx2.YlnY+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in Qdx2.YlnZ+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(YbW extras)sharp_rows)Yez auth_rates 200[].
Import QcM QdhE QkI.
Definition auth_byte:N:=2000000000000.
Lemma tail_checked:base_walk Qdx2.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk Qdx2.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QGY.YwD YRc Qdx2.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaN YRc(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End QejL.
Module QejM.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qf4 Qe4 QiD Qfy QcK QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker.
Import QgO QcF Qdk.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 QdRB QaH QxB QdRD QdRR QdRU Qdjp Qdjq Qdjs Qdjt Qdjw Qdk0 Qdhl QdU8 Qdjx.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem Ymc5:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(Ybk _ _ _(Yad _ _ Ycw Yl5g)).
intros input ctxt s0 k((M&_) &A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Ybk _ _ _(Yad _ _(Yad _ _ Ycw YlVK) (Yad _ _ YlVL(Yad _ _ covered_creation_finish(Yad _ _ Depth(Yad _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M&_) &Driver) &V&F&D&N&C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(Ybk _ _ _(Yad _ _ Ycw Call)).
intros input ctxt s0 k((M&_) &P);exact(route_process_unchecked_system_transaction _ M P).
Qed.
End QejM.
Module QejN.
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
Import List.
Import QQ QJ QcM Qfb Qga QPY QdkF Qkz Qnf QdkT QdkU Qpn.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdVI QdXZ Qng.
Definition reef_rows:=known(setters|+ (strlit "htab_del",1255862677366)) [].
Definition reef_loops:=Yl5F(fun _ _ _=>None).
Definition rollback_rows:=Ygn lean_rate reef_rows reef_loops[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition rollback_quote p:=awalk lean_rate reef_rows reef_loops[]rollback_rows 200[]p.
Definition pass_fee:=Eval vm_compute in match rollback_quote journal_body with Some n=>n|None=>0 end.
Print pass_fee.
Lemma quote_checked:awalk lean_rate reef_rows reef_loops[]rollback_rows 200[]journal_body=Some pass_fee.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma reef_valid:holds root start reef_rows.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(Ylu _ _ _ _ _ _(Yl6w F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma loops_valid:YBe root start reef_loops.
Proof. apply YkVE,Yl5G;intros l e q n Q;discriminate. Qed.
Lemma rollback_valid:List.Forall(Yby lean_rate root start)rollback_rows.
Proof.
unfold rollback_rows;apply YOv;[exact reef_valid|exact loops_valid|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque rollback_rows journal_body awalk pass_fee reef_rows reef_loops.
Lemma rollback_alive s:reached root start journal_body s ->mapped s ->has_heap s ->YcD lean_rate s journal_body pass_fee.
Proof.
intros R M H;refine(YkaC lean_rate reef_rows reef_loops[]rollback_rows root start reef_valid loops_valid(List.Forall_nil _)rollback_valid 200%nat journal_body[]pass_fee s quote_checked R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End QejN.
Module QejO.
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
Import Qab QaZd QaM QaX QaP Qw9 Qau QaCn.
Import QN QT QJ Qe4 Qfy QvS Qy4 QwR QXI QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 Qbf FrameIterationWork QG.
Import QU QcG QQ Qng QbBy QaE QazV QazW QbBw ProtectedGlobal QbZ.
Import Q5v QdL0 QcM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdkF Qkz QdXZ QejN.
Import Lia.
Local Opaque restore_pass pass_fee.
Theorem reef_loop {F} root(start s:state 64 F):reached root start YEG s ->mapped s ->has_heap s ->Yd8 lean_rate s YEG(restore_pass+4+(4+pass_fee)*YB2 s).
Proof.
intros At M Hp.
refine(paid_early_exit lean_rate root start journal_guard journal_body(fun st n=>n=YB2 st)pass_fee restore_pass _ _ _(YB2 s)s At M Hp eq_refl).
- apply YrG;[vm_compute;reflexivity|].
intros x r t k _;exact(@Yeg F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+exact(proj1(rollback_alive root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+exfalso;exact(YiD journal_body eq_refl x t _ E).
- intros st n v res u _ Map ->Guard Nz Pos Run Nt.
assert(Positive:0<YB2 st).
{ destruct(Yaps st v Guard Nz)as(snap&len&S&L&Less);unfold YB2,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiD journal_body eq_refl(dec_clock st)u _ Run).
+exists(YB2 u);split;[exact(Yapt(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.
Definition loop_fee:=restore_pass+4+(4+pass_fee)*YbO.
Definition reef_fee:=Eval vm_compute in 1+(loop_fee+2).
Print reef_fee.
Theorem reef_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->Ybv lean_rate QG.entry_call start(Yh guestFn_state_restore)reef_fee.
Proof.
intros start Decl M.
change(Ybv lean_rate QG.entry_call start(Seq YEG(panLang.Return(Const(n2w 0)))) (1+(loop_fee+2))).
apply paid_seq.
2:{ apply YrG;[vm_compute;reflexivity|].
intros x r t k _;refine(@Yeg F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(YeZc before initial Decl)as(Count&Cap).
destruct(YeZX start(proj1 M)Count)with(p:=YEG)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfHA start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfH2 start u(proj1 M)R).
- exact At.
- intros r t k E G W;destruct(reef_loop _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold loop_fee;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End QejO.
Module QejP.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qmi Qfb FrameIterationWork.
Import QBS.
Import QiX Qlx QdX QC2 Qga QcM.
Import words.
Import QDf Qrk Qik QdJH QdaB QdMC.
  Import QdkE QdkC.
Definition lean_rate:N:=2000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YvU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YBe root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Import QdkF.
Definition direct_digits:=least(known(YbW nil)sharp_rows) (known(fst YYi) (snd YYi)).
Definition direct_cost:=Eval vm_compute in tier lean_rate direct_digits no_loops 100[] (Yh guestFn_pre_modexp).
Print direct_cost.
Lemma direct_exp {F} root(start:state 64 F):Ybv lean_rate root start(Yh guestFn_pre_modexp)modexp_paid.
Proof.
refine(grown_paid root start direct_digits _ _ _ _).
- apply least_holds;[exact(Yh9 root start[] (List.Forall_nil _))|]. apply fine_rows;apply known_ok;exact(proj1(YlIq F))||exact(proj2(YlIq F)).
- vm_compute;reflexivity.
Qed.
End QejP.
Module QejQ.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qav QbP QIS QaW QJk QG Qdg QhS QaH.
Import words.
Import finite_map.
Import panSem panProps.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qaj QaW QaX Qa5 Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv.
Import option.
Import asm.
Import list.
Import alist.
Import Qaq.
Import QaW Qf0.
Import QdV QaX QcC Qa5 Q81.
Import QfG Q5N Qn0 QN QU Qaj QaH QJ Qfv QbL Qaf QG QbP.
Import Parameters SourceSemantics.
Import QbQQ Qj5 Qdg QbP QaEr QaEv Qab.
Import QfG QCQ Qn0 QdV Q81 Q5N QY QN QT QJ Qav Qaq QcC QaH QG Qak Qc9 Qaf QU QhS QaW Qf0 QbL QaM Qaj.
Import SourceSemantics Parameters.
Import QfG Qdg QaM Qfv Qaj QaH QZT QaEv QB9 QacV Q6n QcC Qav Qas Qau Qa8 QaT QG QJ Qaf QY QU QT QN Q8b QdB QVa QfQ Qab QaP Qaq QxB QbL Qa5 Qao QlD.
Import ffi.
Import Qzk QU.
Import FrameIterationWork Qex Qf0.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qaj Qab QaH Qaf QG Qak Qaq Qc9 QbP QhS Qdu Qao Qav QY Qdg QJ QT QN QxB QF5 QB9.
Import QaX QbOc Q6n QbQQ Qao Qega QaW QcC Qbx QG.
Import QXB QbQQ QaX QbOc Qegm QdV.
Import panLang.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ymc6 mark allowed:Prop:=mark system_body=false/\excludes_site(Yip mark allowed)(fun _=>true)system_body=true.
Lemma sys_code {F}(start sys:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->panSem.code sys=Yi.
Proof. intros C Top;exact(YJ _ _ C _ _ Top). Qed.
Lemma Ymc7 {F} mark parent(start sys s:state 64 F)q:YqC mark parent ->Ymc6 mark(Yjw mark) ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys q s ->mark q=true ->exists x,reached system_body sys parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_) (Off&Initial)C Top At M.
destruct(Ygi mark _ _ D P system_body sys s q(sys_code _ _ C Top)Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top R)Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):Prop:=match ds with|[]=>True|d::rest=>match descend d p with Some q=>Ymc6(YJ9 rest mark) (Yjw(YJ9 rest mark)) /\route_off rest mark q|None=>False end end.
Theorem Ymc8 {F} ds mark body goal(start sys last:state 64 F):unique_route ds mark body goal ->route_off ds mark body ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys goal last ->exists entry,reached system_body sys body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H O C Top R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;cbn[route_off]in O;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail);destruct O as(O1&O2).
destruct(IH b Tail O2 C Top R)as(u&At&Steps).
destruct(Ymc7 _ _ start sys _ _ Parents O1 C Top At(YbRB _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Theorem Ymc9 {F} mark fn body arg sites(start sys en:state 64 F):YbSL mark fn body arg sites ->Ymc6 mark Ymt ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys body en ->exists p s m,List.In p sites/\reached system_body sys p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s/\reached p s body en.
Proof.
intros((D&P) &Header&_&_&Fn&Only&Args) (Off&Initial)C Top R;pose proof(sys_code _ _ C Top)as Cs.
destruct(Ygi _ _ _ D P system_body sys en body Cs Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbSH in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top At)Marked)as Member;change(List.In p(YUM fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ Cs _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfD v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YmcA {F}(start sys en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ya1 en ->exists prep,reached system_body sys preparation prep/\reached preparation prep Ya1 en/\ Yx en=Yx prep.
Proof.
intros C Top Site;pose proof(sys_code _ _ C Top)as Cs;destruct depth_origins as((D&P) &Only).
destruct(Ygi _ _ _ D P system_body sys en Ya1 Cs eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:YbqW p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top Seen)Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Ymc7 _ _ start sys _ _ A(conj eq_refl eq_refl)C Top Seen eq_refl)as(u5&P5&X5).
destruct(Ymc7 _ _ start sys _ _ B(conj eq_refl eq_refl)C Top P5 eq_refl)as(u6&P6&X6).
destruct(Ymc7 _ _ start sys _ _ D1(conj eq_refl eq_refl)C Top P6 eq_refl)as(u7&P7&X7).
destruct(Ymc7 _ _ start sys _ _ E(conj eq_refl eq_refl)C Top P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold YbAW in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbAX in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YJ _ _ Cs _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAR,One)))by(vm_compute;reflexivity).
unfold Y86 in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg3Q _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
Theorem YmcB {F}(start sys depth:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ya1 depth ->exists prep o ls rt child t msg,reached system_body sys preparation prep/\ reached preparation prep Ya1 depth/\Yx depth=Yx prep/\ reached system_body sys root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls rt/\ evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C Top At;pose proof(sys_code _ _ C Top)as Cs;destruct(YmcA start sys depth C Top At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(Ymc7 _ _ start sys _ _ First(conj eq_refl eq_refl)C Top P eq_refl)as(v&Pv&Ev).
unfold QbP.after_open_site in Ev;inversion Ev;subst.
destruct(Ymc7 _ _ start sys _ _ Mid(conj eq_refl eq_refl)C Top Pv eq_refl)as(w&Pw&Ew).
unfold YP3 in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(Ymc7 _ _ start sys _ _ Upper(conj eq_refl eq_refl)C Top Pw eq_refl)as(o&Ro&Edge).
pose proof(YJ _ _ Cs _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yecj o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNd YP3=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfD v Sh)as(child& ->)end.
match goal with E:evaluate(YfN,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
Theorem YmcC {F}(start sys x:state 64 F)msg:panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys root_open x ->Ya x(strlit "msg")msg ->exists en,reached system_body sys Yco en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Yco en root_open x.
Proof.
intros C Top Site Msg;pose proof(sys_code _ _ C Top)as Cs;destruct root_parent_chain as(A&B&D&G).
destruct(Ymc7 _ _ start sys _ _ A(conj eq_refl eq_refl)C Top Site eq_refl)as(s1&At1&E1).
destruct(Ymc7 _ _ start sys _ _ B(conj eq_refl eq_refl)C Top At1 eq_refl)as(s2&At2&E2).
destruct(Ymc7 _ _ start sys _ _ D(conj eq_refl eq_refl)C Top At2 eq_refl)as(s3&At3&E3).
destruct(Ymc7 _ _ start sys _ _ G(conj eq_refl eq_refl)C Top At3 eq_refl)as(en&At&E).
assert(Path:reached Yco en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQu YbQs)en YbQs s3)in E.
inversion E;subst;match goal with R:evaluate(YbQu,_)=(None,_) |- _=>apply YbQy in R;subst end.
unfold YbQs in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQr in E2;inversion E2;subst;unfold YbQq in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
  Definition YmcD(p:prog 64):=match p with DecCall _ _ f _(Dec _ _ _ _)=>bool_decide(f=strlit "process_message_call")|_=>false end.
Definition YmcE(f:funname):=negb(existsb(fun n=>bool_decide(f=n))YCk).
Example invoke_outside:forallb(YaF YmcD YmcE)(functions guestAst)=true/\ excludes_site YmcD YmcE system_body=true/\YmcD YcQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YmcF {F}(sys s:state 64 F):panSem.code sys=Yi ->~reached system_body sys YcQ s.
Proof. destruct invoke_outside as(A&B&M);intros C R;pose proof(YaU _ _ A _ _ _ _ C B R)as Bad;rewrite M in Bad;discriminate Bad. Qed.
Lemma YmcG {F}(start sys en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys YcA en ->exists depth,reached system_body sys Ya1 depth/\reached Ya1 depth YcA en.
Proof.
intros C Top At;pose proof(sys_code _ _ C Top)as Cs;destruct delegation_body_origin as(Decl&Parents);destruct delegation_call_checked as(Way&Only).
destruct(Ygi Yf9x(fun _=>false)Yfzd Decl Parents system_body sys en YcA Cs eq_refl eq_refl At eq_refl)as(site&caller&Prior&Edge& [No|(f&args&ls&rt&Tag&Here&Call&Eq)]);[discriminate No|].
assert(Inv:Yd26 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Tag).
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top Prior)Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct(Ymc8 _ _ _ _ start sys caller Way ltac:(vm_compute;repeat split;reflexivity)C Top Prior)as(depth&Rd&Steps).
exists depth;split;[exact Rd|].
exact(reached_child _ _ _ _ _ _(YdH _ _ _ _ _ Steps)Edge).
Qed.
End QejQ.
Module QejR.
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
Import Qau Qa8 QZ QaP QaM QY QJ Qab QQ Qac Qxb Qiz Qaf.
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
Import Qtu Qms QzX Qaw Qah QNr QL1 QSO QuD QbS QaJ QY.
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
Import QG QN Qai QQ QZ QaM QcO QJ Qab Qaw Qah Qac Qtu Q7K QIg QCd QuD QUJ Qfa.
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
Import Qbs QaP QdB Qah QQ QG QN QJ Qaf QY QaT Qau Qas QZ Qab QU Qac ProtectedGlobal Qaw QT Qaj QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QTW QaG QavN Qava Qa8 Qhx Qc7 Qgy Qdh Qhf Qgr Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QeT QuH QcE Qb7 QbS QUJ Qai QaJ QdOi QdOj.
Open Scope N_scope.
Import Qegd Qege.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qah QU Qaw QaX Qgq QdV QY QaJ QlD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qah QU Qaw QBa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qah QU QfG QaJ QaG QBa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qah QU Qaw QaX Qgq QdV QbQU QaNa QaKi QaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qah QU Qaw QaX Qgq QdV QY QaJ QlD.
Import alignment.
Import Qao QdV Qgq QaNa QaX QbQU Qnh QfG Q6n QaH QxB Qca QaG QBa QaJ QaKi Qf0 QejQ.
Import panLang.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YmcH input ctxt s0 k sys o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlyR start lower ->reached QG.entry_call start system_body sys ->reached system_body sys root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->exists te,Yhv o msg te.
Proof.
intros D start U P Created Top Ro Time Omsg.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YmcC start sys o msg C Top Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(Ymc9 _ _ _ _ _ start sys en process_callers(conj eq_refl eq_refl)C Top Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
pose proof(Yay _ _ _ _ Pw);pose proof(Yay _ _ _ _ Path).
destruct I as[<-|[<-|[]]].
{ destruct(Created w msg(reached_trans _ _ _ _ _ _ Top Rw)ltac:(lia)Mw)as(te&Empty).
exists te;unfold Yhv,Yl in*;rewrite(f_equal fst Data:memory o=memory w);exact Empty. }
destruct(Ymc8 _ _ _ _ start sys w ordinary_route_checked ltac:(vm_compute;repeat split;reflexivity)C Top Rw)as(e&Re&Route).
destruct(Ymc9 _ _ _ _ _ start sys e route_callers(conj eq_refl eq_refl)C Top Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(reached_trans _ _ _ _ _ _ Top Re)as Re0;pose proof(reached_trans _ _ _ _ _ _ Top Rc)as Rc0.
pose proof(YcSo _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YJ _ _ C _ _ Re0)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- apply(Yg3X input ctxt s0 k sc e w o _ lower D U P Rc0);[|exact Mc|exact Re0|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcHm _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(Yay _ _ _ _ Pc);pose proof(Yay _ _ _ _ Steps);lia.
- exfalso;exact(YmcF sys sc(YJ _ _ C _ _ Top)Rc).
Qed.
Theorem YmcI input ctxt s0 k sys en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YlyR start(lower+1) ->reached QG.entry_call start system_body sys ->lower<=clock en ->~reached system_body sys YcA en.
Proof.
intros D start U P Created Top Time At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj C(YQ _ _ _ D)).
destruct(YmcG start sys en C Top At)as(depth&Rdepth&Tail).
pose proof(QaJ.Yay _ _ _ _ Tail)as T2.
destruct(YmcB start sys depth C Top Rdepth)as(prep&o&ls&rt&child&t&m&Prep&Path&Same&Ro&Enter&Run& -> &Named).
assert(T:lower<=clock t)by(pose proof(Yay _ _ _ _ Path)as L;change(clock depth<=clock t)in L;lia).
change(Yx depth=Yx t)in Same.
pose proof(reached_trans _ _ _ _ _ _ Top Ro)as Ro0.
destruct(Y17 input ctxt s0 k o ls rt t child lower D U P Ro0 Enter Run T)as(_&Fr&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
assert(Mt:memory depth=memory t)by exact(f_equal fst Same).
assert(Active:YF depth child)by(unfold YF;rewrite G;exact Ev).
pose proof(YXd _ _ _ Run)as Step;change(clock t<clock o-1)in Step.
destruct(YmcH input ctxt s0 k sys o m(lower+1)D U P Created Top Ro ltac:(lia)Named)as(te&Empty).
destruct(Yd23 input ctxt s0 k o ls rt t child lower D U P Ro0 Enter Run T m te Named Empty)as(Link&_&_&Ct&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Top Rdepth))as Md.
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Qbm.Ycn depth child _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yf9z depth en child m Md Active Cells ltac:(unfold Yl in*;rewrite Mt;exact Link)Tail)as(te' &c&T' &C' &Ne).
unfold Yl in*;rewrite Mt in T',C';rewrite Ct in T';injection T' as<-;rewrite Zero in C';injection C' as<-;exact(Ne eq_refl).
Qed.
Theorem YmcJ:covered_starts(fun _ _ s0 k=>forall sys en,reached QG.entry_call(set_clock k s0)system_body sys -> ~reached system_body sys YcA en).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k+2);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(YwI input ctxt s0(k+2) (0+1+1)D U1 P1 Seeds1)as Systems1.
intros sys en Top At.
refine(YmcI input ctxt s0(k+2) (YdT 2 sys) (YdT 2 en) (0+1)D U1 P1 _(Yi4 2 _ _ _ _ Top)_(Yi4 2 _ _ _ _ At)).
- intros x msg Rx Tx Nx;exact(YlyU input ctxt s0(k+2) (0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx).
- change(0+1<=clock en+2);lia.
Qed.
End QejR.
Module QejS.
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
Import QN QT QaP QJ QY QG QaT QkC QbY QaEx Qh5 Qaz Qab.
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
Import QN QT QG QY Qe4 Qfy QcK QcL Qgf QJ QcM QfH.
Import QdOm QdPD Qkw QkI QdKf QcK Qgf QJ QxI.
Import Q5v Qdk QcL FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QehB Qej0 QdbH QejI QaH QcU Qeh9.
Import QG8 QkI QdkF Qkw QGF.
Import QdbH QehB.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation creation_body:=(Yh guestFn_process_create_message).
Local Abbreviation call_body:=(Yh guestFn_process_message_call).
Section AtCost.
Variables frames_total done_charge:N.
Definition YmcK:=(strlit "state_restore",QdXZ.capped_restore_price)::Qdk3.YlVS.
Local Abbreviation flat_env:=(Yi3 YmcK).
Definition YmcL:=(strlit "state_restore",QIb.YIj)::YmcK.
Definition YmcM d:list(mlstring*N):=[(strlit "state_restore",Qej3.reef_fee);(strlit "pre_modexp",Qeh8.modexp_paid);(strlit "run_frames",frames_total);(strlit "set_delegation",d)].
Definition YmcN l v:option N:=option_map worst(way_spine v(YIC[]flat_env)flat_env(Ybp l)6%nat creation_body).
Definition YmcO l:option N:=match Ylzb(Yi3 YmcL) []Yjc with Some v=>YmcN l v|None=>None end.
Definition rows_of d:option(list(mlstring*N)):=match row_table[]flat_env(YmcM d) [strlit "depth0_prepare"]with None=>None|Some l0=>match Ymc3 YmcK l0 done_charge with None=>None|Some m=>let l1:=(strlit "process_message",m)::l0 in match YmcO l1 with None=>None|Some c=>let l2:=(strlit "process_create_message",c)::l1 in match Ylzb flat_env l2 call_body with None=>None|Some q=>Some((strlit "process_message_call",q)::l2)end end end end.
Example YggK:QehC.stop_at 6%nat creation_body=Yjc.
Proof. reflexivity. Qed.
Lemma restore_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "state_restore"))=Some(Yh guestFn_state_restore).
Proof. vm_compute;reflexivity. Qed.
Lemma port_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. vm_compute;reflexivity. Qed.
Section Rows.
Context {F:Type} (root:prog 64) (start0 x:state 64 F).
Hypothesis Top:reached QG.entry_call start0 root x.
Hypothesis Once:YmbW start0.
Hypothesis Done:QejJ.done_rounds Qeh8.lean_rate start0 done_charge.
Hypothesis G:List.Forall(Ya0 root x)YmcK.
Hypothesis Frames:Ybv Qeh8.lean_rate root x(Yh guestFn_run_frames)frames_total.
Hypothesis Restore:Ybv Qeh8.lean_rate root x(Yh guestFn_state_restore)Qej3.reef_fee.
Hypothesis Tail:forall u,reached root x Yjc u ->YbY Yjc u(Yh guestFn_state_restore)QIb.YIj.
Local Opaque exit_price YIC Ybp Yi3 exit_quote Ymc3 way_spine Ylzb row_table.
Lemma YmcP l c:Ycq Qeh8.lean_rate root x(Ybp l) ->YmcO l=Some c ->Ybv Qeh8.lean_rate root x creation_body c.
Proof.
intros R Q;unfold YmcO in Q;destruct(Ylzb _[]Yjc)as[v|]eqn:Qv;[|discriminate Q].
unfold YmcN in Q;destruct(way_spine _ _ _ _ _ _)as[o|]eqn:Qo;[|discriminate Q];injection Q as<-.
pose proof(YAO root x YmcK G)as E.
refine(YlJp Qeh8.lean_rate root x creation_body o(Ymc2 v _ _ _ Qeh8.lean_rate root x(YS7 root x[]flat_env E(List.Forall_nil _))E R 6%nat creation_body o Qo _)).
rewrite YggK;intros u Ru Mu Hu.
assert(Gt:List.Forall(Ya0 Yjc u)YmcL).
{ apply List.Forall_cons;[refine(QdPQ.put_given _ _ _ _ _ _(Tail u Ru));vm_compute;reflexivity|exact(Ylzn _ _ _ _ _ Ru G)]. }
exact(Ylzl Qeh8.lean_rate Yjc u _[]Yjc v(YAO _ _ _ Gt) (QdPQ.YkuG _ _ _)Qv u(reached_root _ _)Mu Hu).
Qed.
Lemma put_row l f body n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some body ->Ycq Qeh8.lean_rate root x(Ybp l) ->Ybv Qeh8.lean_rate root x body n ->Ycq Qeh8.lean_rate root x(Ybp((f,n)::l)).
Proof. intros D R P;refine(YzH Qeh8.lean_rate root x l f n R _);intros ps0 b rt0 L;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Theorem YmcQ d l:Ybv Qeh8.lean_rate root x(Yh guestFn_set_delegation)d ->rows_of d=Some l ->Ycq Qeh8.lean_rate root x(Ybp l).
Proof.
intros D Q;unfold rows_of in Q.
destruct(row_table _ _ _ _)as[l0|]eqn:Q0;[|discriminate Q].
destruct(Ymc3 _ _ _)as[m|]eqn:Q1;[|discriminate Q].
destruct(YmcO _)as[c|]eqn:Q2;[|discriminate Q].
destruct(Ylzb _ _ call_body)as[q|]eqn:Q3;[|discriminate Q];injection Q as<-.
pose proof(YAO root x YmcK G)as E.
assert(R0:Ycq Qeh8.lean_rate root x(Ybp l0)).
{ refine(Ykse Qeh8.lean_rate root x[]flat_env[strlit "depth0_prepare"]E(List.Forall_nil _) (YmcM d)l0 _ Q0).
refine(put_row _ _ _ _ restore_port(put_row _ _ _ _ port_decl(put_row _ _ _ _ run_decl(put_row _ _ _ _ YfuC(QdPQ.YkuG _ _ _)D)Frames) (Qeh8.direct_exp root x))Restore). }
assert(R1:Ycq Qeh8.lean_rate root x(Ybp((strlit "process_message",m)::l0))).
{ refine(put_row l0(strlit "process_message")Yco m _ R0 _);[vm_compute;reflexivity|].
refine(Ymc4 Qeh8.lean_rate YmcK l0 done_charge m root start0 x Top Once _ G R0 Q1).
intros y Ry;exact(Done y(reached_trans _ _ _ _ _ _ Top Ry)). }
assert(R2:Ycq Qeh8.lean_rate root x(Ybp((strlit "process_create_message",c)::(strlit "process_message",m)::l0))).
{ refine(put_row _(strlit "process_create_message")creation_body c _ R1(YmcP _ _ R1 Q2));vm_compute;reflexivity. }
refine(put_row _(strlit "process_message_call")call_body q _ R2(Ylzl Qeh8.lean_rate root x _ _ _ _ E R2 Q3));vm_compute;reflexivity.
Qed.
End Rows.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YmcR:Yx9 Qeh8.lean_rate(Yh guestFn_state_restore)Qej3.reef_fee.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(Qej3.reef_restore _ _ k D M).
Qed.
Definition YmcS C:=Yx9 C(Yh guestFn_run_frames)frames_total.
Definition YmcT C:=covered_starts(fun _ _ s0 k=>QejJ.done_rounds C(set_clock k s0)done_charge).
Theorem system_rows C:C<=Qeh8.lean_rate ->YmcS C ->YmcT C ->Yjy YDS YDp ->YI3 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya0 QG.entry_call start)YrP/\ forall sys,reached QG.entry_call start system_body sys ->forall d l,Ybv Qeh8.lean_rate system_body sys(Yh guestFn_set_delegation)d ->rows_of d=Some l ->Ycq Qeh8.lean_rate system_body sys(Ybp l)).
Proof.
intros Le Frames Finish A Bl.
assert(R:YmcS Qeh8.lean_rate).
{ refine(Ybk _ _ _ Frames);intros input ctxt s0 k H s Re M Hp.
refine(YGi C Qeh8.lean_rate s _ _ Le _ M Hp(H s Re M Hp));vm_compute;reflexivity. }
assert(Fin:YmcT Qeh8.lean_rate).
{ refine(Ybk _ _ _ Finish);intros input ctxt s0 k H s Re Dw M Hp.
refine(YGi C Qeh8.lean_rate s _ _ Le _ M Hp(H s Re Dw M Hp));vm_compute;reflexivity. }
refine(Ybk _ _ _(Yad _ _(Yksv A Bl)(Yad _ _ R(Yad _ _(Yad _ _ YmbX(Yad _ _ Fin YlzL)) (Yad _ _(Yad _ _ QdXZ.state_restore_covered YmcR)QejM.Ymc5))))).
intros input ctxt s0 k(G&Hr& (Once&Done&Tail) & (Undo&Reef) &Cheap);cbv zeta;pose proof(Yksp _ _ G)as L;split;[exact L|].
intros sys Rx d l Hd Q.
refine(YmcQ system_body(set_clock k s0)sys Rx Once Done _(Qj6.YhI _ _ _ _ _ _ _ Rx Hr) (Qj6.YhI _ _ _ _ _ _ _ Rx Reef) (fun u Ru=>Tail u(reached_trans _ _ _ _ _ _ Rx Ru))d l Hd Q).
apply List.Forall_cons;[refine(QdPQ.put_given _ _ _ _ _ _(QdPQ.Yku9 _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply Qdk3.YlVU;[exact(Cheap sys Rx)|].
refine(List.Forall_impl _ _ L);intros a;exact(QdPQ.YkuA _ _ _ _ Rx a).
Qed.
Theorem YmcU C l:C<=Qeh8.lean_rate ->YmcS C ->YmcT C ->Yjy YDS YDp ->YI3 ->rows_of 0=Some l ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya0 QG.entry_call start)YrP/\ forall sys,reached QG.entry_call start system_body sys ->Ycq Qeh8.lean_rate system_body sys(Ybp l)).
Proof.
intros Le Frames Finish A Bl Q.
refine(Ybk _ _ _(Yad _ _(system_rows C Le Frames Finish A Bl)QejR.YmcJ)).
intros input ctxt s0 k((L&All) &Free);cbv zeta;split;[exact L|].
intros sys Rx;refine(All sys Rx 0 _ _ Q).
intros en At;exfalso;exact(Free sys en Rx At).
Qed.
End AtCost.
End QejS.
Module QejT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qfy QXC Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn Qc6 QcM.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qfy QXC Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn Qc6 QcM.
Import Lia.
Import Qac Qev QfH Qad.
Import QdWq QuH.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma sys_follows:follows_scan sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sys_floor:floor_ok sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sys_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YbB z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yo8;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YAN tail_mark Yti(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlB6 _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(Yew _ _ _ _(proj2(proj2(proj2 YlB5))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
Theorem sys_builder_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YjD z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YjD=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yo8;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YAN tail_mark Yti(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlB6 _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(Yew _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
  Lemma system_exchange {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok sys_body=true -> (forall d,(forall z,reached sys_body(YdT 1 s)YbB z ->room s<=room z+d) -> (forall z,reached sys_body(YdT 1 s)YjD z ->room s<=room z+d) ->Yd8 rate s sys_body(price+byte*d)) ->Yd8(rate+byte)s sys_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(Yew _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached sys_body(YdT 1 s)YbB z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_suffix(YdT 1 s)z(YdT 1 t)r M R(YZ6 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached sys_body(YdT 1 s)YjD z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_builder_suffix(YdT 1 s)z(YdT 1 t)r M R(YZ6 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QejT.
Module QejU.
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
Import Qau Qa8 QaP QaM Qcz QJ Qab Qxb Qiz QzM.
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
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qu8 Qnq QIw QW2 QL1 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcrn QOY Qt9 QSO Qcsi Qcsc QuD QF1 QAm QkT.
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
Import QN QaM Qp9 QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qt9 Qcv8 Qcv9 QAK QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QkT QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D QSY QUJ Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import Q7v Q2P QK4 Qc3c QkT QUT QzM Q6g QcvA QSY.
Import Qbs QFk QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qcz Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 Qap QaR.
Import QaX Q4l QVe Qb11 Qic QdDV Qd9B QdDW QUJ QdOe QdPP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QdPD Qgf QdPK QbY QdPQ QdSU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdVx.
Import QdWh Qw3 QdWp.
Import QT QN QJ Qcz Qfy Qab QdIW QdPn QcM.
Import QejT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:N:=Eval vm_compute in match row_price[] (fun _=>None) []short_exit with Some n=>n|None=>0 end.
Definition merge_exit:prog 64:=Seq Y8o short_exit.
Definition YmcV(merge:N):N:=1+(YE Y8o+(merge+0)+exit_fee).
Definition YmcW(base merge:N):N:=1+(YE Ybs+(base+0)+YmcV merge).
Lemma YmcX:row_price[] (fun _=>None) []short_exit=Some exit_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma nothing_known {F} root(x:state 64 F):YhX root x(fun _=>None).
Proof. intros f ps body rt m _ H;discriminate H. Qed.
  End QejU.
Module QejV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qfy QXC Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn Qc6 QcM.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qfy QXC Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn Qc6 QcM.
Import Lia.
Import Qac Qev QfH Qad.
Import QdWq QuH.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma sys_follows:follows_scan sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sys_floor:floor_ok sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sys_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YbB z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yo8;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YAN tail_mark Yti(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlB6 _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(Yew _ _ _ _(proj2(proj2(proj2 YlB5))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
Theorem sys_builder_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YjD z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YjD=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yo8;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YAN tail_mark Yti(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlB6 _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(Yew _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
  Lemma system_exchange {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok sys_body=true -> (forall d,(forall z,reached sys_body(YdT 2 s)YbB z ->room s<=room z+d) -> (forall z,reached sys_body(YdT 2 s)YjD z ->room s<=room z+d) ->Yd8 rate s sys_body(price+byte*d)) ->Yd8(rate+byte)s sys_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(Yew _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached sys_body(YdT 2 s)YbB z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_suffix(YdT 2 s)z(YdT 2 t)r M R(YZ6 2 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached sys_body(YdT 2 s)YjD z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_builder_suffix(YdT 2 s)z(YdT 2 t)r M R(YZ6 2 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QejV.
Module QejW.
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
Import Qau Qa8 QaP QaM QJ Qab Qxb Qiz QzM.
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
Import Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qu8 Qnq QIw QW2 QL1 Qcrd QH7 QVP Qcrb QDo QM7 QPM Qcro Qcrn QSO Qcsi Qcsc QuD QF1 QAm.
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
Import QN QaM QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qcv8 Qcv9 QAK QH7 QUU Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import QzM.
Import Qbs QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcL QdDV Qd9B QdDW QdPP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QfH QdPD Qgf QdPK QbY QdPQ QdSU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdVx.
Import QdWh Qw3 QdWp QGF.
Import QT QN QJ Qfy Qab QdIW QdPn QcM.
Import QfH QejT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QejU.
  Lemma YmcY {F} C D root(start:state 64 F)p n:C<=D ->floor_ok p=true ->Ybv C root start p n ->Ybv D root start p n.
Proof. intros Le Ok R s At M H;exact(YGi C D s p n Le Ok M H(R s At M H)). Qed.
Lemma YmcZ C D p n:C<=D ->floor_ok p=true ->Yx9 C p n ->Yx9 D p n.
Proof.
intros L Fl P;refine(Ybk _ _ _ P);intros input ctxt s0 k Q;exact(YmcY C D _ _ p n L Fl Q).
Qed.
End QejW.
Module QejX.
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
Import Qau Qa8 QaP QaM Qcz QJ Qab QQ Qxb Qiz QzM.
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
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qu8 Qnq QIw QW2 QNr QL1 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcrn QOY Qt9 QSO Qcsi Qcsc QuD QF1 QAm QkT.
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
Import QG QN QQ QaM Qp9 QcO QJ Qab QzM Q9S QEA QV6 Q75 QrT Qt9 Qcv8 Qcv9 QAK QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QkT QCn Qd3i Qd3h Qd65 Qd3Z Qd2Z Q9g Qd9A Qd9B Qd9C Qd9D QSY QUJ Q5h Qd0b Qd98 Qd3W Qd90 Qd9E QdBY QdBZ QdBw QdC7 QdC8 QdDV Qfa QdDW QvS.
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
Import Q7v Q2P QK4 Qc3c QkT QUT QzM Q6g QcvA QSY.
Import Qbs QFk QaP QdB QQ QG QN QJ QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qcz Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 Qic QcK QcL QuH QdDV Qd9B QdDW QUJ QdOe QdPP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QfH QdOm QdPD QkI Qgf QdL4 QdPK QbY QdPQ QdSU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdVx.
Import QdWh Qw3 QdWp.
Import QT QN QQ QJ QG Qcz Qfy Qab QdIW QdPn Qc6 QcM.
Import QfH QuH Qkn QXC QejV.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QejU QejW.
  Theorem Ymca C base byte mb merge(L:list(mlstring*N))rows plain n(x:S):List.Forall(Ya0 sys_body x)L ->Ycq C sys_body x(Ybp rows) -> (forall p m,plain p=Some m ->Ybv C sys_body x p m) -> (forall d,(forall z,reached sys_body(YdT 2 x)YbB z ->room x<=room z+d) ->YbY sys_body x merge_program(merge+mb*d)) -> (forall d,(forall z,reached sys_body x YjD z ->room x<=room z+d) ->(forall z,reached sys_body x YbB z ->room x<=room z+d) ->Ybv C sys_body x YcTE(base+byte*d)) ->surcharge(YmcW 0 merge)plain(Yi3 L) (Ybp rows)sys_body=Some n ->mapped x ->has_heap x ->Yd8(C+(byte+mb))x sys_body(n+base).
Proof.
intros Gl Paid Plain Merge Builder Quote Mx Hx.
refine(system_exchange C(n+base) (byte+mb)x Mx Hx sys_floor _).
intros d Outer Program.
assert(Bd:Ybv C sys_body x YcTE(base+byte*d)).
{ apply Builder.
- intros z Rz;exact(Program(YdT 2 z)(Yi4 2 _ _ _ _ Rz)).
- intros z Rz;exact(Outer(YdT 2 z)(Yi4 2 _ _ _ _ Rz)). }
pose proof(YAO sys_body x L Gl)as E.
assert(Body:Ybv C sys_body x(Yh guestFn_incorporate_tx_into_block) (YmcW 0 merge+(base+(byte+mb)*d))).
{ rewrite incorporation_body_exact.
assert(Ret:Ybv C sys_body x short_exit exit_fee).
{ exact(Yksd C sys_body x[] (fun _=>None) []short_exit exit_fee(nothing_known _ _) (List.Forall_nil _) (YkuG _ _ _)YmcX). }
assert(Exit:Ybv C sys_body x merge_exit(YmcV(merge+mb*d))).
{ eapply Y0c;[refine(paid_seq _ _ _ Y8o short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge+mb*d)0).
+intros ps body rt H;pose proof Yku6 as D;rewrite H in D;injection D as ->.
exact(YrG C sys_body x merge_program(merge+mb*d)ltac:(vm_compute;reflexivity) (Merge d Outer)).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold YmcV,Y8o;lia. }
eapply Y0c;[refine(paid_seq _ _ _ Ybs merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(base+byte*d)0).
+intros ps body rt H;pose proof Yku7 as D;rewrite H in D;injection D as ->;exact Bd.
+vm_compute;reflexivity.
+intros;discriminate.
- unfold YmcW,YmcV,Ybs;rewrite N.mul_add_distr_r;lia. }
rewrite<-N.add_assoc.
exact(surcharge_ok(YmcW 0 merge)plain _ _ _ _ _ _ Plain E Paid Body sys_body n Quote x(reached_root _ _)Mx Hx).
Qed.
Theorem Ymcb C D base byte mb merge L rows plain n:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->List.Forall(Ya0 sys_body sys)L/\Ycq C sys_body sys(Ybp rows) /\(forall p m,plain p=Some m ->Ybv C sys_body sys p m) /\(forall d,(forall z,reached sys_body(YdT 2 sys)YbB z ->room sys<=room z+d) ->YbY sys_body sys merge_program(merge+mb*d))) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YjD z ->room sys<=room z+d) ->(forall z,reached sys_body sys YbB z ->room sys<=room z+d) ->Ybv C sys_body sys YcTE(base+byte*d)) ->C+(byte+mb)<=D ->surcharge(YmcW 0 merge)plain(Yi3 L) (Ybp rows)sys_body=Some n ->Yx9 D sys_body(n+base).
Proof.
intros Tables Builder Le Quote.
refine(YmcZ(C+(byte+mb))D sys_body(n+base)Le sys_floor _).
refine(Ybk _ _ _(Yad _ _ Tables Builder)).
intros input ctxt s0 k(T&B)sys Root Ms Hs.
destruct(T sys Root)as(Gl&Paid&Plain&Merge).
exact(Ymca C base byte mb merge L rows plain n sys Gl Paid Plain Merge(B sys Root)Quote Ms Hs).
Qed.
End QejX.
Module QejY.
Import QUi Qcmm Qcin Qcml QlL Qcmn QnI Qms QC9 QT2 Qu4 QIN QfQ Qcmo QNr QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ.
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
Import Qag QCN.
Import QWd QYs.
Import QdB QFr.
Import Qcb QbX QqU QRR QYa QQX QN6 Qnq QBv Qln QWW QVZ QBB Qsg Qlt QAN QXX Qa8.
Import QMJ QUZ.
Import Qas QXF Qfy Qan QKb Qg8 Qai QHB QG Qau QaT Qae QYQ QN QT Qaf QJ QaP Qcz QbV Qao QY Qab Qeg QUi Qcmm Qcin Qcml QlL Qcmn QnI Qms QC9 QT2 Qu4 QIN QfQ Qcmo QNr QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg.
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
Import Qcb Qas Qfy QT Qan QKb Qg8 Qai QJ QbX Qab QqU Qsg QQX QBv QHB QRR QN6 QBB Qlt QN Qau QG QAN Qcz QbV Qae QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB.
Import QFr QWd QUZ QYs QXF QaT QUU Qtu Qic Qsg Qag Qaf QY Qab Qae Qau Qlt QO2 QIw Qcoh Qd0a QYQ QN6 QEX Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qfy Qdkh Qoq Qcnf QdIw Qcz.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdke.
Import SiteTracker Qdq7.
Import Qdq8 Qdrl.
Theorem Ymcc input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->YkPz start sys out en packet bs pl rows n bo arr ->YlgP lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya6 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k R Piece);lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YUg item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0K sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(YldL _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(YldM input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(YlgQ input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly ltac:(now rewrite G)Hi Rx).
Qed.
End QejY.
Module QejZ.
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
Import QT QJ QbY QQ Qai Qc7 QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QaJ QbY Qiz Qas QHm QaM QG QT QJ QQ QbV Qaf Qai Qoz QTO QaP QcE Qhl Qeg Qhx Qj7 QY QBa QaH Qab Qah Qaw Qao Qfv.
Import finite_map alist.
Import QT Qq7 QQ Qai Qaf QJ Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM Qaf QaM QQ QbM QJ QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QXC QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic Qai QbS QbV QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI QdJ2.
Import panSem.
Import panProps.
Import QT QQ QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QXC QcM QdPl QbV QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qab Qxp Qaf QdPp QdQ0 QdPo QdPq QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QuH QwR QcL QcK QeT Qdk QdQ1 QdTc QdPl QdTd Qdkn Qdkj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QXC Qfy SiteTracker QuH.
Import Qdq7 Qdq8 Qdrb Qdrc Qdrd Qdrl QejY QehH.
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YB QG.entry_call start(lower+1).
Hypothesis P:YA QG.entry_call start(lower+1).
Hypothesis Seeds:YbR start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Ymcd sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YjD s ->Ylzt(lower+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:lower+1+1<=clock fh)by(pose proof(YldK _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yac _ _ _ D)as Base.
destruct(Ylfr sys0 s(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkQ2 input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(Ymcc input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Facts hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem Ymce:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YjD s ->Ylzt 0 s).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(Ylzu 2 s(Ymcd input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 s) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ At))).
Qed.
End Facts.
End QejZ.
Module Qeja.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK Qgf QjG Qy4 QwR QXI Qap Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdkd Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ Qe7 Qap Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QdTa QdPm.
Import QdWk IRPreSettled.
Import words alignment.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH QcK Qgf QcM Qw3 QbZ QiD QDw.
Import IRPreSettled QdWk QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import Qdkd Qdkj QdVT Qdtk Qdtm Qdtn QdVL IRPreSettled.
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
Import QT QN QJ QbY Qap Qc7 QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QG QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ Qe4 QiD Qfy QcK Qgf QjG QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT Qap QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ Qe7 Qap Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QdPm QdPn.
Import QcK Qgf QjG IRBackCapBuilderShift.
Import Qab QdPp QdQ0 QdPo QdPq QdPm QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QcK QdQ1 QdTc QdPl QdWk.
Import QdXC IRPreSettled.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdtq.
Import QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi.
Open Scope N_scope.
Import Qa8 QXI.
Open Scope N_scope.
Import Qdu5 Qdu6 QehO QehP QehW Qehd QehU.
Import Qdu5 QehV QehU QehT QehF Qdrd.
Open Scope N_scope.
Import Qehi.
  Local Abbreviation least_rate:=Qdrs.least_rate.
Local Abbreviation low_price:=QehI.low_price.
Definition Ymcf terminal:N:=terminal+row_fixed+(YE YNc+Y4L)*1747626+Y4L*1966078+tail_cost 0 0 0+(YE outer_loop+row_fixed)*1966078.
Definition system_from terminal:N:=low_price 0 0+Ymcf terminal+Yma6.
Eval vm_compute in(system_from economical_price).
Eval vm_compute in Y4L.
Lemma Ymcg e L:e<=19*L+300000 ->L<=6291456 ->e<=Y4L.
Proof. intros;change Y4L with(19*6291456+300000);lia. Qed.
Local Opaque QehI.low_price Ymcf Yma6 Yma7 Y4L YmaU system_from Yma9.
Section Systems.
Context(C low extra terminal flat:N)(short:N ->N).
Hypothesis Least:least_rate<=C.
Hypothesis Rates:low+extra<=C.
Hypothesis Flat_top:flat<=Y4L.
Hypothesis Short_top:forall L,short L<=19*L+300000.
Hypothesis Any_round:covered_starts(fun _ _ s0 k=>Ybv low QG.entry_call(set_clock k s0)Yhj terminal).
Hypothesis Flat_round:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbB z ->settled YbB z low extra Yhj flat).
Hypothesis Short_round:forall L,covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbB z -> (forall q y,List.In q Yxt ->reached YbB z q y ->QehZ.YmaG L y) ->settled YbB z low extra Yhj(short L)).
End Systems.
End Qeja.
Module Qejb.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 Qgf Qy4 QwR QXI Qap Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT QU Qq7 QaL Qa8 QaP Qab Qxb Qiz QzM QaM QQ QbM QJ QN Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdkd Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qap QQ QN QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM QaL Qfy QcM QdPi QdPl QdTa Qc6 QdPm.
Import IRPreSettled QdjA.
Import words alignment.
Import QU QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap FrameIterationWork QJ.
Import QaM QU QdX Qfb Qik Qga Qoe QdJH Qgf Qc6 QcM Qw3 QbZ QiD QDw.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import Qdkd Qdkj QdVT Qdtk Qdtm Qdtn QdVL IRPreSettled.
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
Import QT QN QJ QbY Qap QQ Qc7.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QT QN QJ QQ QU Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT QU Qq7 QQ QJ QN Qau.
Import HostMemory.
Import QaL Qa8 QaP Qab Qxb Qiz QzM QaM QQ QbM QJ QN Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qe4 QiD Qfy Qgf QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM QaL Qfy QcM QdPi QdPl QdPm QdPn.
Import Qgf IRBackCapBuilderShift.
Import Qab QdPp QdQ0 QdPo QdPq QdPm QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QdQ1 QdTc QdPl.
Import QdXC IRPreSettled QdjA.
Import QdTd QdjC QdVL Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi.
Open Scope N_scope.
Import Qa8 QaL QXI.
Open Scope N_scope.
Import Qdu5 Qdu6 QehO QehP QehW Qehd QehU QdjA.
Import Qdu5 QehV QehU QehF Qdrd.
Open Scope N_scope.
Import Qehi.
Import Qdu7 Qeja.
    Definition list_slope:N:=102689282126.
Lemma square_bound(x y:N):4*(x*y)<=(x+y)*(x+y).
Proof.
destruct(N.le_ge_cases x y)as[L|L];[replace y with(x+(y-x))by lia;generalize(y-x)|replace x with(y+(x-y))by lia;generalize(x-y)];intro d;ring_simplify;nia.
Qed.
Lemma list_trade s e:40*e+19*s<=19*251658240+16000000 ->s*e<=73728*list_slope.
Proof.
intro H.
pose proof(square_bound(40*e) (19*s))as B.
pose proof(N.mul_le_mono _ _ _ _ H H)as T.
replace(4*(40*e*(19*s)))with(3040*(s*e))in B by ring.
unfold list_slope;lia.
Qed.
Lemma list_product m c d L e:128*m+144*c<=d ->128*m+144*c+40*L<=251658240 ->e<=19*L+400000 ->e*(m*c)<=list_slope*d.
Proof.
intros D Heap Cost.
set(s:=128*m+144*c)in*.
pose proof(list_trade s e ltac:(lia))as Price.
pose proof(square_bound(128*m)(144*c))as P.
replace(4*(128*m*(144*c)))with(73728*(m*c))in P by ring.
apply(N.mul_le_mono_pos_l _ _ 73728 ltac:(lia)).
rewrite(N.mul_comm e),N.mul_assoc.
eapply N.le_trans;[apply N.mul_le_mono_r;exact P|].
change(s*s*e<=73728*(list_slope*d)).
rewrite<-N.mul_assoc,(N.mul_comm s(s*e)),N.mul_assoc.
exact(N.mul_le_mono _ _ _ _ Price D).
Qed.
  Definition list_unit:N:=Eval vm_compute in(YE outer_loop+row_fixed+Y4L)/128+1.
Definition list_inner:N:=Eval vm_compute in(YE YNc+Y4L)/144+1.
Definition Ymch terminal:N:=terminal+row_fixed+tail_cost 0 0 0.
Definition Ymci:N:=Eval vm_compute in list_unit+list_inner+list_slope.
Print Ymci.
Lemma affine_parts m c d a b i j:128*m+144*c<=d ->a<=i*128 ->b<=j*144 ->a*m+b*c<=(i+j)*d.
Proof.
intros D A B;rewrite N.mul_add_distr_r.
apply N.add_le_mono.
- eapply N.le_trans;[apply N.mul_le_mono_r;exact A|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
- eapply N.le_trans;[apply N.mul_le_mono_r;exact B|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
Qed.
Local Opaque Y4L list_unit list_inner list_slope.
Lemma tail_arith a b g h i j k l p q r:a<=b+g+h ->i<=j+k ->g+l+k<=p ->h<=q ->r+i+l+a<=r+j+b+(p+q).
Proof. lia. Qed.
Lemma tail_linear terminal e m c d:128*m+144*c<=d ->e<=Y4L -> (YE YNc+e)*(m*c)<=list_slope*d ->YmaU terminal e m c<=Ymch terminal+Ymci*d.
Proof.
intros D E P;unfold YmaU;pose proof(YmaT e m c)as T.
assert(Row:row_cost e c<=row_fixed+(YE YNc+e)*c).
{ unfold row_cost,row_fixed,Ykw1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:YE outer_loop+row_fixed+Y4L<=list_unit*128)by(vm_compute;discriminate).
assert(B:YE YNc+Y4L<=list_inner*144)by(vm_compute;discriminate).
pose proof(affine_parts m c d(YE outer_loop+row_fixed+e) (YE YNc+e)list_unit list_inner D ltac:(lia)ltac:(lia))as K.
unfold Ymch.
change Ymci with(list_unit+list_inner+list_slope).
rewrite(N.mul_add_distr_r(list_unit+list_inner)).
rewrite(N.mul_add_distr_r _ e m)in K.
exact(tail_arith _ _ _ _ _ _ _ _ _ _ _ T Row K P).
Qed.
Lemma Ymcj(sys z:state 64 HostMemory.HostMemory)C d terminal flat(short:N ->N):flat<=Y4L ->(forall L,short L<=19*L+300000) ->mapped z ->has_heap z ->pair_at 0 sys z ->YmaI z 0 0 ->room sys<=room z+d ->Ybv C YbB z Yhj terminal ->normal_paid C YbB z Yhj flat -> (forall L,(forall q y,List.In q Yxt ->reached YbB z q y ->QehZ.YmaG L y) ->normal_paid C YbB z Yhj(short L)) ->Yd8 C z YbB(Ymch terminal+Ymci*d).
Proof.
intros Flat_top Short_top M H(tx&out&m&Ts&Slot&Cell&Few&Le&All) (tx1&sources&Cz& (out1&m1&D&Ts1&Slot1&Cell1&Le1&Top&Peak&Counts) &Compact)B Term Normal Short.
rewrite Ts in Ts1;injection Ts1 as<-.
pose proof(proj2 Slot1)as O;rewrite(proj2 Slot)in O;injection O as<-.
pose proof(proj2 Cell1)as Read;rewrite(proj2 Cell)in Read;injection Read as<-.
set(c:=N.min D((d-128*w2n m)/144)).
assert(Cbound:128*w2n m+144*c<=d).
{ pose proof(N.Div0.mul_div_le(d-128*w2n m)144);unfold c;lia. }
assert(Actual:forall st,reached YbB z YgE st ->0<=clock st ->exists ptr a,Ya st(strlit "inner")ptr/\Yao st ptr 24 a/\w2n a<=c).
{ intros st R L.
destruct(All st R L)as(ptr&a&P&Sd&_&S).
destruct(Counts st R L)as(ptr1&a1&P1&Sd1&N1).
unfold Ya in P,P1;rewrite P in P1;injection P1 as<-.
pose proof(proj2 Sd1)as T;rewrite(proj2 Sd)in T;injection T as<-.
exists ptr,a;split;[exact P|split;[exact Sd|]].
apply N.min_glb;[exact N1|apply N.div_le_lower_bound;lia]. }
destruct(N.eq_dec D 0)as[Zero|Pos].
- refine(YZk C z _ _ _(YmaV C terminal z flat tx out m c M H Ts Slot Cell Actual Term Normal)_).
apply tail_linear;[exact Cbound|exact Flat_top|].
assert(c=0)as ->by(unfold c;lia);rewrite !N.mul_0_r;apply N.le_0_l.
- set(L:=Yma9 0(w2n m)D).
specialize(Short L(fun q y I R=>Compact _ _ _ _ Cz(proj2 Slot)(proj2 Cell)Peak Pos q y I R(N.le_0_l _))).
refine(YZk C z _ _ _(YmaV C terminal z(short L)tx out m c M H Ts Slot Cell Actual Term Short)_).
apply tail_linear;[exact Cbound|exact(Ymcg _ L(Short_top L)(list_top _ _ _))|].
refine(list_product _ _ _ L _ Cbound _ _).
+destruct(proj1 Peak)as[Zero|[Heap _]];[contradiction|].
unfold L,Yma9;rewrite(proj2(N.eqb_neq _ _)Pos).
pose proof(N.Div0.mul_div_le(251658240-128*0-128*w2n m-144*D)40);unfold c;lia.
+pose proof YmaX;pose proof(Short_top L);lia.
Qed.
End Qejb.
Module Qejc.
Import QMg QtQ QCz Qzh QZ Qat.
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
Import QhU Qag Qaf QY QIN.
Import QWd QYs.
Import QnI QdB QFr QtQ.
Import Qcb QcY QbX QqU Qer QRR QCL QuB Qcz QbV QYa QQX QN6 Qnq QBv QcD Qln QWW QVZ QBB Qsg Qlt QAN Qzh QXX QAd Qa8 QcA QMg QlL QMJ QUZ QCz QaC QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QnO Qai QJ Qab QHB QaQ QN Qat QG Qay Qxk QvH QtF Qxc QfQ Qd3 QJ4 Qcy Qau QZ QaT QU QYQ Qbi QeP Q7g QVb Qd1.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXH Qd2f Qd2s QcnN QcnM.
  Import QiD Qd33 QdIb QdIf Q6G.
Import Qeha QehZ QehU Qdu3 Qdkd.
Definition compact_at {F}(mid:state 64 F)tx sources lower:=forall a outtab m D,charged mid a ->Yl mid tx 32=Word outtab ->Yl mid outtab 24=Word m ->YmaA F sources a(w2n m)D ->D<>0 ->forall q inner,List.In q Yxt ->reached YbB mid q inner ->lower<=clock inner ->YmaG(Yma9 a(w2n m)D)inner.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(YdE arr)item p k \/Q p k in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqO reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydg u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybs b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybw=Some(ValWord buf) ->FLOOKUP(globals b)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbI b msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock mid ->YjK b bs tx buf arr ->Ye7 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya6 start ws ->YbG b msg ->Yj b=Yj en ->Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlC en dir ->Yaz en ws item ->YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->96<=w2n stop-w2n packet ->Yom tailfin en tx packet ->YCZ item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,mid) ->reached Ybs b YbB mid ->let High:=YdL(YdE arr)item in Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfh owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YPg arr buf tx packet msg c len) ->Yav Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjZ b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yl mid tx 32=Yl b tx 32/\Yn8 b mid tx/\Yh5 mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yde sources b n) /\ (forall p k,Yde sources p k ->w2n packet+96<=w2n p) /\ compact_at mid tx sources lower/\ forall inner,reached YbB mid YgE inner ->lower<=clock inner -> (exists X,YhG inner h0 sources X) /\Ykb mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNq input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&SnapOuter&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yde sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnV tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)Ybs b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yed mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->YjZ b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjG bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yde sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(YnV tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcI tailfin h0(Yq r) (Yau r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YId mid bs tx msg fence first owns Q Src _ _).
- exact(Yixr mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yey mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdG mid dir(YnY Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(YxC mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yixq b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyF b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact(proj1(proj2(proj2 SnapOuter)))|];split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|split;[intros p k J;exact(proj1(SrcSpan p k J))|]]].
assert(NibOrigin:FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Ykv input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YB6 pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YB6 pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfh owns lo bs arr buf a).
{ intros a J;refine(YiyH bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybw=Some(ValWord buf)).
{ rewrite(proj2(Yai _ _(proj1 builder_key_checks)Ybs b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya6 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
split.
2:{
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya9 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjk0 mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjD;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap]. }
unshelve epose proof(Qdkg.site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya9 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjk0 mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjD;lia. }
intros a tab m D1 Charge Slot Count Peak Short q y Iq Ay Cy.
destruct(Loop q y Iq Ay Cy)as(((X1&T1&W1&RowsI&_& (Hist&_) &_) &_) &_).
exact(YmaH mid y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns sources h0 X1 a tab m D1 T1 W1 RowsI Hist(proj1 Directory)Charge Slot Count Peak Short).
Qed.
End Qejc.
Module Qejd.
Import QUi Qcmm Qcin Qcml QlL Qcmn QnI Qms QC9 QT2 Qu4 QIN QfQ Qcmo QNr QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ QZ.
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
Import Qag QCN.
Import QWd QYs.
Import QdB QFr.
Import Qcb QbX QqU QRR QYa QQX QN6 Qnq QBv Qln QWW QVZ QBB Qsg Qlt QAN QdJ QXX Qa8.
Import QMJ QUZ.
Import Qas QXF Qfy Qan QKb Qg8 Qai QHB QaQ QG QvH QtF Qxc Qau QaT Qae QYQ QN QT Qaf QJ QaP Qcz QbV Qao QY Qab Qeg QUi Qcmm Qcin Qcml QlL Qcmn QnI Qms QC9 QT2 Qu4 QIN QfQ Qcmo QNr QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QZ.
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
Import Qcb Qas Qfy QT Qan QKb Qg8 Qai QJ QbX Qab QqU Qsg QQX QBv QHB QRR QN6 QBB Qlt QN Qau QG QAN QvH QtF Qxc Qcz QbV Qae QdJ QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB.
Import QFr QWd QUZ QYs QXF QaT QUU Qtu Qic Qsg Qag Qaf QY Qab Qae Qau Qlt QO2 QIw Qcoh Qd0a QYQ QN6 QEX QaQ Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QvH QtF Qxc QiD Qfy QdIg Qoq Qcnf QdIw Qcz.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdPl Q6G QehN Qejc.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,z) ->lower<=clock z ->reached Ybs b YbB z ->YkPz start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,(forall h,Yn sys h ->w2n h<=w2n tx) /\w2n tx+72<=w2n(Yq outer) /\Yb8 b tx/\(forall p k,Yde sources p k ->w2n tx+96<=w2n p) /\FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yn8 b z tx/\Yh5 z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\ (forall p k,Yde sources p k ->owns p k)) /\ compact_at z tx sources lower/\ forall inner,reached YbB z YgE inner ->lower<=clock inner -> (exists X,YhG inner h0 sources X) /\Ykb z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya6 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k R Piece);lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YUg item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0K sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(Qejc.site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Outer0&Fields0&Dir0&Rt&High0&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split;[apply(Fields(Build_record_table 32 20 24 8));[unfold Qa0.tx_rows;cbn[List.In];tauto|change(Yl b tx 32=panSem.Word(Yq outer));rewrite<-Outer0;exact(proj2(proj1(proj2 Dir0)))]|split;[exact Fields|split;[intros p k J;pose proof(High0 p k J);lia|]]]];split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qejd.
Module Qeje.
Import Classical.
Import Ast HostMemory.
Import QuD Qxb Q2B Q3i QXc QGi QY1 Q15 Q3u QBs QDo Q3h QHR Qkf Q2h QTy QnN Q4S ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q Q2T Qj5 Q4v QUk Q5g QzH Qwr QzI Q44 Q5b QEm Q42 Q1N Q4C QVJ QIg.
Import Q5u Q5R Q4Z Q3J QFk QyC QQA QTc Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA.
Import SourceSemantics.
Import finite_map.
Import QZ0 Q6M Q8y QXJ QaBb QaY6 QasO Q9h Qa0a Q1e Qa0y QasH Qqm QaZp QaY3 QaoC.
Import words alignment.
Import Qcht Qcio Qcin Qcip Qciw Qcnd Qcne.
Import Base.
Import Qb89 QW0 Qchh QcqQ Qai1 QavS Qazj Qazk Q5N Qgn QtJ QQw Qb0x QcYL QcYM QY7 QcoS QNp QJZ QN7 Qb0w QceX QceY Qrr Qq8 Q77 QcfM QcfL QcfK QcfC QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M QcfT Qccn Qcck Qccl Qccm Qccp QcfU QcWd Q7m QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QcY1 QcYe Q74 QcZC QYg QcY0 QwY QbE5 QbB1 QbAy QbB0 Q9d QbQg QQa QZj Q8p QbBU QbBV QbBX Q93 QU1 QbQb QbQc QbQd QbQe QbQf QPj QAU Q5O Q1K QZT QF5 QxB Q8V QdL Qqo Qoa QLu QIL QCI QuK Qi2 Qe4 QSV QfR Qmk MessageFields QIS QJk QRI QU2 QAt QV5 Qaqm QG5 Q4M Qzk QvO QPr QDC Qwi Q8v QzT QbOU Qbgb QbsI QbsX QD7 QbRR Q59 QUh QW5 Qxw QTO QBa Qfv QTP Qrl QcZF QbsZ QbsK Qbgc Q9e Qbis QbRf QP8 QcWi Qos QbsY QbsL QcWj Qbgd QcQc QcQT Q8s Qiv QpN Qzt Qb5d Q9P Q9F Qb5e Qb5f QfG QjJ Q2I.
Import QQ2 QTK QkC RunInvCont QKY Qhx QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF Qu6 QEU QDH QLw QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QnX QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsR QsJ QOa QNo QNU QOi QwZ Qe7 QAT QEW QJy QKG QDL RmdEffect ShaEffect QOL QIJ QOu QCJ QHP Qj0 Qkm Qv8 QDD QL7 QCO Qw6 Qmx FirstDirectRows QnJ Qg7 QDN QSM QjN QRz QRU QcF Qdu Qbs QbZ QuX QFg SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 QpC CoreSites3 Qr0 Qko QIB LinDom LinRel QEw QPP SiteTracker QbQz QRo Qh8 Q7S QbRZ QPa QPO Qoz Qtb QbL QBG QsL Qkt QU5 QE6 QadW Qex Qo3 QaMd QzF QCF QAx QbLV QcZG Qui Qao Qub Qgz Q20 QBb QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO Qjl Qkj Qgk Qfs Ql8 Qgx Qpe QjW BBPc BBJump BBSwap Qem QjT QgV QsT QgU Qpy QmJ QSN Qcnu Qcnv Qsp Qcnx Qcny FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ BBCopy QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB QJ0 Q6j Q8f.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3d QSO QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Qc3c QkT Qiz Q6g QUT QTz Q5Q QcpU QcpV QZK QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal Qgy Qg4 QaX Qdh Qhf Qgr Qb8 Qgt QfU Qfw Qbb QBR Qh5 QmM Qhl Qgv Qj7 Qh7 QLe QYL QZl QZB QOZ QZP QZ5 QbY QaJ QdW QaP Qcc QEL Qit Qt8 QPS QXt QZ2 QVi QQO QWJ Q1S Q18 QzX Qq7 QQG QchV QJE QaH QK4 Qcpb QXe QPX Qcq4 Qtu Q9k QcvB QctM QcHh QcO QF0 Q6Q Qcv5 Q2P.
Import panProps.
Import QCN QYs QnI QFr QYa Qnq Qln QWW QVZ QXX QcA QMg QXF Qcy QYQ Q6R QTt Q3z Q3y QdB Qchs Q99 QcnQ Qac Qcnb Q4o Qciu Qcis QT2 Qcnc QXH Q3P Qms Q4g Qu8 QsN Q9y QZQ Qa8 QcD Qcb QeD Qas Qfy QT QU QKb Qai QJ Qab QqU Qsg QBv QHB QRR QBB QN Qau QG Qay QAN QfQ QbV Q65 Qag Qah QQ QZ QaT QDz QeJ QOc QtQ QQX QWd QMJ QUZ Qcnf.
Import Qcng Q0S Qcnk QcnM Qc5q QcnN QcnP Qaw Qd0Y Qd0Z Qd0d Q5h Q5U Q61 QUJ QcvI Qic QcqR QrT QTs QdG Qk7 QcvD.
Import QOT.OpusSystemCutRun.
Import QOT.OpusSystemCutLate.
Import QOT.OpusSystemCutExtTarget.
Import QOT.OpusSystemCutEntry.
Import QqR QqI QqG QqF Qig Q3z Q3y Qcht Qchv Q77 QaT Qchw QaR Q5f Qha Qbq Qci0 QcfM QcfL QcfC Qac QBB QZ Qfy Qu8 Q3P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcA QQw Qci2 QcD QeD Qas QT QU Qcc QdG Qaw Qa4 Qah QaJ QQ QbM QaH Qai QJ Qab QeJ QciL QciU QOc QF0 QHB QDz QcO QjB QcB Qfv QN Qau QG Qa3 Qay Q61 Qt8 QTs QfQ QcHh QbV Qk7 Qcnf Q0S Q9k Q5U Qciw QTt Q4o QqU Qcj4 QcjA QcjB Qc9M QcjF Qcj5 Qcj8 Qcj2 QtQ Qms QBv QcjM QcjL QT2 QAF QnI QMJ QsN Qcmo Qcnd Qcne Qcpd Qcpe Qcpf QctF QctJ QctK QaX Qcb Qb8 QcjJ QctL QctM QcvC QcvB Qcnn Qcpb QK4 Qd0d QcvD.
Import QOT.OpusSystemCutRun.
Import QOT.OpusSystemCutLate.
Import QOT.OpusSystemCutBind.
Import Qd1M.OpusSystemCutAreaPublication.
Import Qd1N.OpusSystemCutLaterReady.
Import Qd1O.OpusSystemCutHistoryDriverTables.
Import Qd1O.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qfw Qb8C.
Import Qd1O.OpusSystemCutFirstScan.
Import Qd1O.OpusSystemCutFirstSeed.
Import Qd1O.OpusSystemCutFirstMark.
Import QOT.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdIw QdIx QdIy.
  Definition Ymck(start sys inc:S):Prop:=exists b first,reached QG.entry_call start YaO b/\reached YaO b body first/\ Y3b Yk7 b Yon first sys/\reached QG.entry_call start body sys/\ reached body sys YeJ inc.
Definition Ymcl(start sys inc:S):Prop:=exists b,reached QG.entry_call start YaO b/\Yx1 Yk7 b sys/\reached YaO b body sys/\ reached QG.entry_call start body sys/\reached body sys YeJ inc.
Theorem Ymcm input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YeJ inc ->lower<=clock inc ->Ymcl start sys inc \/Ymck start sys inc.
Proof.
intros D start U P Rs Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yay _ _ _ _ Seen)as Down.
assert(Late:YlM body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(YjaR sys inc _(proj1 Ms)Late)as(target&Target).
destruct(Y0O input ctxt s0 k sys lower target D Rs Target ltac:(lia)U P)as(b&Rb&Path&_).
pose proof Path as Path2;rewrite(proj1 beacon_call_shape)in Path2.
destruct(YfzA Yk7 Yon b sys(path_mapped _ _ _ _ M Rb)Path2)as(first&Rf&_&Entry&Cases).
assert(Rf2:reached YaO b body first)by(rewrite(proj1 beacon_call_shape);exact Rf);clear Rf Path2.
destruct Cases as[->|After];[left;exists b|right;exists b,first];repeat split;assumption.
Qed.
Lemma later_merge_facts input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->Yfx start(lower+1+1) ->lower+1+1<=clock inc ->Ymck start sys inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeJ inc/\YkPz start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yay _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:YlM body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaR sys inc _(proj1 Ms)Late).
destruct(YjaQ input ctxt s0 k(lower+1)D U2 P2(YwI input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaO b body sys).
{ destruct Target as(target&Target);destruct(Y0O input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(Yfo start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YGa start sys bs arr M(Yac _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YCL sys)by exact(YjAU input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(YkQ0 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YDY sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma beacon_merge_facts input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->lower+1+1<=clock inc ->Ymcl start sys inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeJ inc/\YkPz start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Time(b&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:YlM body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(YhnU input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcc.Yyf b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdS start sys bs arr).
{ change(YdS start(Yj sys)bs arr);rewrite Fr.
exact(YiqF input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YD bs)).
{ destruct(Yecy input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(Yfo start b b2(proj1 M)Rb B2)as<-.
pose proof(Yai _ _(proj1 Qdh.block_pointer_after_init)YaO b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(Yfo start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6l input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YCL sys).
{ apply(YhqF input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yaz sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(Yfo start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yaz(Yj sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaD b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Ya9 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yl b ws 32=Word(Yq q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YsG sys bs).
{ destruct(Ycxi input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(YsG(Yj sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(YezF input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybw=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(Yj sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yj sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(YkQ1 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YDY sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen Scan))).
Qed.
  Theorem Ymcn input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->Yfx start(lower+1+1) ->reached QG.entry_call start body sys ->reached body sys YeJ inc ->lower+1+1<=clock inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeJ inc/\YkPz start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Rs Seen Time.
destruct(Ymcm input ctxt s0 k(lower+1)sys inc D U P Rs Seen ltac:(lia))as[First|Later].
- exact(beacon_merge_facts input ctxt s0 k lower sys inc D U P Seeds Time First).
- exact(later_merge_facts input ctxt s0 k lower sys inc D U P Seeds Txs Time Later).
Qed.
End Qeje.
Module Qejf.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb7 Qe4 QbS QcK QcL Qgf QuH Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai Qa8 QaP Qcz Qab QbV Qxb Qiz QzM QaM QQ QbM QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QdTa.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH QcK QcL Qgf QcM Qw3 QbZ QDw.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import Qdkj QdVT Qdtk Qdtm Qdtn QdVL IRPreSettled.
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
Import QT QN QJ QbY QQ Qai Qc7 QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QaJ QbY Qiz Qas QHm QaM QG QT QN QJ QQ QbV Qai Qoz QTO QaP QcE Qhl Qeg Qcz Qhx Qj7 QY QBa QaH Qab Qah Qaw Qao Qfv.
Import finite_map alist.
Import QT Qq7 QQ Qai QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QQ QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic Qai QbS Qcz QbV QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QQ QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl Qcz QbV QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qab QdPp QdQ0 QdPo QdPq QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QuH QwR QcL QcK QeT Qdk QdQ1 QdTc QdPl.
Import QdXC IRPreSettled.
Import QdTd QdjC QdVL Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi.
Open Scope N_scope.
Import Qa8 QuH QXI.
Open Scope N_scope.
Import Qdu5 Qdu6 QehO QehP Qejd Qejc QehV QehZ Qdu7 QehE Qeje.
  Lemma pair_clock {F}(c:N)(sys z:state 64 F):pair_at c(YdT c sys)(YdT c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(YdT c st)(Yi4 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YB QG.entry_call start(lower+1).
Hypothesis P:YA QG.entry_call start(lower+1).
Hypothesis Seeds:YbR start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_pair_at(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z,reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->reached Ybs b(While outer_guard Ycz)fh ->Yj fh=Yj b ->evaluate(While outer_guard Ycz,fh)=(None,z) ->reached Ybs b YbB z ->reached sys_body sys YbB z ->lower+1+1<=clock z ->pair_at(lower+1+1)sys z.
Proof.
intros Root0 inc b fh z1 Route Build Frame Visit Entry Loop Tail At Time.
pose proof(Yac _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(Ymcn input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route ltac:(lia))as(out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qejd.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&_&High&_&_&Dir& (owns&Tabs&Cover) &_&All).
refine(Ylk2 start sys z1 bs tx msg fence first owns h0 outer sources(lower+1+1)M(reached_trans _ _ _ _ _ _ Root0 At)Limit Floor Tabs Cover High Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
Theorem system_taken_at sys inc(b:S):reached QG.entry_call start sys_body sys ->reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_taken sys b.
Proof.
intros Root0 Route Build Frame Time.
destruct(Ymcn input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route Time)as(out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&_&_&_&_&_&_&_&_&Builder).
destruct(Builder b Build Frame)as(_&Fields&initialX&_&_&_&_&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Fields(proj1 Input)).
Qed.
End At.
Theorem system_pair_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->accounts_taken sys b) /\ (forall inc b fh z,reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->reached Ybs b(While outer_guard Ycz)fh ->Yj fh=Yj b ->evaluate(While outer_guard Ycz,fh)=(None,z) ->reached Ybs b YbB z ->reached sys_body sys YbB z ->pair_at 0 sys z)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(taken_clock 2 sys b(system_taken_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 inc)(YdT 2 b) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ Route)(Yi4 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail At.
refine(pair_clock 2 sys z(system_pair_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys) (Yi4 2 _ _ _ _ Root)(YdT 2 inc)(YdT 2 b)(YdT 2 fh)(YdT 2 z) (Yi4 2 _ _ _ _ Route)(Yi4 2 _ _ _ _ Build)Frame(Yi4 2 _ _ _ _ Visit)Entry _(Yi4 2 _ _ _ _ Tail)(Yi4 2 _ _ _ _ At) (N.le_add_l _ _))).
exact(YZ6 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End Qejf.
Module Qejg.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf Qy4 QwR QXI Qap Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 QaL Qa8 QaP Qab Qxb Qiz QzM Qaf QaM QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QY QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QXC QiD QdPj QdPn QdPl Qdkd Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ QY Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM QaL Qfy QXC QcM QdPi QdPl QdTa Qc6 Qj6.
Import QdWk IRPreSettled.
Import words alignment.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QY QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH QcK QcL Qgf Qc6 QcM Qw3 QbZ QiD QDw.
Import Qj6.
Import IRPreSettled QdWk QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import Qdkd Qdkj QdVT Qdtk Qdtm Qdtn QdVL IRPreSettled.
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
Import QT QN QJ QbY Qap Qc7 QY QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QG QT QN QJ Qaf Qoz QTO QaP Qhl Qeg Qhx Qj7 QY QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 Qaf QJ QN Qau QG.
Import HostMemory.
Import QaL Qa8 QaP Qab Qxb Qiz QzM Qaf QaM QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QY QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QXC QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe4 QiD Qfy QcK QcL Qgf QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT Qap QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ QY Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM QaL Qfy QXC QcM QdPi QdPl QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab Qaf QdPp QdQ0 QGF QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QcL QcK QeT Qdk QdQ1 QdTc QdPl QdWk.
Import QdXC IRPreSettled.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdto Qdtq.
Import QiD Qfy QXC QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi.
Open Scope N_scope.
Import Qa8 QaL QXI.
Open Scope N_scope.
Import Qdu5 Qdu3 Qdu6 QehO QehP QehW Qehd QehU.
Import Qdu5 QehV QehU QehF Qdrd.
Open Scope N_scope.
Import Qehi.
Import Qdu7 Qeja QdkY Qejb.
  Local Abbreviation least_rate:=Qdrs.least_rate.
Local Abbreviation low_price:=QehI.low_price.
Definition Ymco terminal:N:=low_price 0(Ymch terminal).
Definition Ymcp:N:=Eval vm_compute in Ymci+(YE account_loop+Qdru.row_fee)/128+1.
Print Ymcp.
Eval vm_compute in(Ymco economical_price).
Lemma Ymcq terminal m d:128*m<=d ->low_price m(Ymch terminal+Ymci*d)<=Ymco terminal+Ymcp*d.
Proof.
intro H.
assert(U:YE account_loop+Qdru.row_fee<=(Ymcp-Ymci)*128)by(vm_compute;discriminate).
assert(V:Ymci<=Ymcp)by(vm_compute;discriminate).
unfold Ymco,QehI.low_price.
revert U V;generalize(YE account_loop+Qdru.row_fee)Ymcp Ymci(Ymch terminal);intros r y z f U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Local Opaque QehI.low_price Ymco Ymcp Ymch Ymci Y4L YmaU Yma9.
Section Systems.
Context(C low extra terminal flat:N)(short:N ->N).
Hypothesis Least:least_rate<=C.
Hypothesis Rates:low+extra<=C.
Hypothesis Flat_top:flat<=Y4L.
Hypothesis Short_top:forall L,short L<=19*L+300000.
Hypothesis Any_round:covered_starts(fun _ _ s0 k=>Ybv low QG.entry_call(set_clock k s0)Yhj terminal).
Hypothesis Flat_round:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbB z ->settled YbB z low extra Yhj flat).
Hypothesis Short_round:forall L,covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbB z -> (forall q y,List.In q Yxt ->reached YbB z q y ->QehZ.YmaG L y) ->settled YbB z low extra Yhj(short L)).
Theorem Ymcr:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YjD z ->room sys<=room z+d) ->(forall z,reached sys_body sys YbB z ->room sys<=room z+d) ->Ybv C sys_body sys(Yh guestFn_update_builder_from_tx)(Ymco terminal+Ymcp*d)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ Qehd.joint_system_tables(Yad _ _ Qejf.system_pair_tables(Yad _ _ Any_round(Yad _ _ Flat_round(Yad _ _(QejZ.Ymce Ycw YeF)(YmaZ _ Short_round)))))))).
intros input ctxt s0 k(Facts&Tables&Pairs&Rate&Normal&Known&ShortRow)sys Root d Acc Bound s At Ms Hs.
change(reached sys_body sys YjD s)in At;change(Yd8 C s YjD(Ymco terminal+Ymcp*d)).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(proj2(Tables sys Root))as Outer;destruct(Pairs sys Root)as(Accounts&Pair).
destruct(QehP.system_builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs&Enter).
destruct(Accounts inc b Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yao(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yao(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YZk C s _ _ _(QehI.low_counted C s(Ymch terminal+Ymci*d)tx acc m Least Ms Hs(Known sys s Root At)Ts Slot Cell _)(Ymcq terminal(w2n m)d ltac:(lia))).
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
pose proof(reached_trans _ _ _ _ _ _ Root Az)as Rs.
destruct(QehP.Ylzx b s z(proj1 Ms)Fs Enter Rz)as(fh&Visit&Entry&Loop&Tail).
assert(Cb:charged b 0).
{ destruct(proj1(Tables sys Root)inc b Seen Build Fb)as(_&tx2&acc2&c2&T2&S2&C2&_&Ch);destruct Ch as(tx3&acc3&c3&T3&S3&C3&_).
exists tx3,acc3,c3;split;[exact T3|split;[exact S3|split;[exact C3|apply N.le_0_l]]]. }
pose proof(Pair inc b fh z Seen Build Fb Visit Entry Loop Tail Az)as Two.
pose proof(Outer inc b fh z 0 Seen Build Fb Visit Entry Loop Tail Az Cb)as Lists.
assert(Low:low<=C)by(clear -Rates;lia).
assert(Term:Ybv C YbB z Yhj terminal).
{ intros x Rx Mx Hx;refine(YGi low C x _ _ Low scan_floor Mx Hx _).
exact(YhI _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx). }
refine(Ymcj sys z C d terminal flat short Flat_top Short_top Mz Hz Two Lists(Bound z Az)Term _ _).
- intros x r y w Rx Mx Hx E Nm W;exact(Yljl _ _ _ _ low extra C scan_floor Rates(Normal sys z Root Az)x r y w Rx Mx Hx E Nm W).
- intros L Ready x r y w Rx Mx Hx E Nm W;exact(Yljl _ _ _ _ low extra C scan_floor Rates(ShortRow L sys z Root Az Ready)x r y w Rx Mx Hx E Nm W).
Qed.
End Systems.
End Qejg.
Module Qejh.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QY QW2 QNr QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdkd Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPl QdTa Qc6 Qj6.
Import IRPreSettled Qdj9.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVR QdVU Qdqa QdVL Qdj9 IRPreSettled.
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
Import QT QN QJ QbY Qac Qc7 QY QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import Qac QbY Qiz Qas QHm QaM QG QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QY QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qu8 Qnq QY QW2 QNr QL1 QfQ QAF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe4 QiD Qfy QcK QcL Qgf QjG QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QN QbQ QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPl QdPn.
Import QcK QcL Qgf QjG IRBackCapBuilderShift Qdk Qj6.
Import Qab QdPp QdQ0 QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QcL QcK Qdk QdQ1 QdTc QdPl QyQ Qyd.
Import QdXC Qdj9 IRPreSettled.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QehJ QdYD QehK Qehn QdqZ.
Import QehY QehZ.
Import Qeiv.
Local Opaque row_quote leaf_rows YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Local Opaque quick_call lean_price add_fee remove_body_fee.
Theorem system_build_row L:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbB z -> (forall q y,List.In q Yxt ->reached YbB z q y ->YmaG L y) ->settled YbB z witness_rate lean_extra Yhj(lean_price L)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ YlWO(Yad _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At Compact.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya0 QG.entry_call(set_clock k s0)YMv).
{ intros ps p sh E;change(fst YMv)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjG.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
destruct(lean_checked L)as(price&Q&Small).
refine(QdrY.YlfP YbB z witness_rate lean_extra Yhj price(lean_price L)_ Small).
refine(Yl7T YbB z witness_rate lean_extra row_quote row_open _ row_rows _(quick_call L)_ 60 Yhj _ Q).
- intros p n Qp;exact(YhI _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n Lk Fl Qf;exact(YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf)).
- pose proof(fun p n Qp=>YhI _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n Lk Fl Qf=>YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf))as InnerRows.
pose proof(YhI _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n Lk Sp;destruct(quick_cases L f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Qeiu.index_at_rate YbB z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Qehr.add_at_rate YbB z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>Yldz y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(QehZ.add_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Qehm.remove_at_rate YbB z witness_rate lean_extra _ _);intros y Ry;exact(QehZ.remove_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
Qed.
End Qejh.
Module Qeji.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK Qgf Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QXC QdPj QdPn QdPl Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbZ.
Import extra.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM Qfy QXC QcM QdPl QdTa Qc6.
Import QdWk IRPreSettled.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH QcK Qgf Qc6 QcM Qw3 QbZ QDw.
Import IRPreSettled QdWk QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import Qdkj QdVT Qdtk Qdtm Qdtn QdVL IRPreSettled.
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
Import QT QN QJ QbY Qc7 QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QG QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QXC QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QJ Qe4 Qfy QcK Qgf QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QN QbZ QAX.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import Qva Qasa QaM Qfy QXC QcM QdPl QdPn.
Import QcK Qgf IRBackCapBuilderShift.
Import Qab QdPp QdQ0 QdPo QdPq QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QcK QdQ1 QdTc QdPl QdWk.
Import QdXC IRPreSettled.
Import QdTd QdjC QdVL Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qejg.
  Definition Ymcs:N:=Eval vm_compute in Ymco QehL.economical_price.
Print Ymcs.
Theorem Ymct rate:1600000000000<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YjD z ->room sys<=room z+d) ->(forall z,reached sys_body sys YbB z ->room sys<=room z+d) ->Ybv rate sys_body sys(Yh guestFn_update_builder_from_tx)(Ymcs+Ymcp*d)).
Proof.
intro Le;change Ymcs with(Ymco QehL.economical_price).
refine(Ymcr rate 1600000000000 0 QehL.economical_price Qeix.lean_price Qeiv.lean_price _ Le _ Qeiv.lean_price_small QehL.economical_rate Qeix.system_build_row Qejh.system_build_row).
- eapply N.le_trans;[|exact Le];vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
End Qeji.
Module Qejj.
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
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import Qc6 QJ Qyd QfH.
Import QkI Qkw Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qam Qap Qaz QZ Qa6 QuX QbZ QcR Qab.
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
Import QG QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import Qc6 QJ Qyd QfH.
Import QkI Qkw Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6 QcR Qua Qga QuG QLX QLL QFd Qtg QMr QMo Qtk QMs QMt QBH.
Open Scope N_scope.
Import QduR QjS.
Local Opaque evaluate Yi guestAst source_work normal_quote_using YbW YaN Ybo walk known Yez.
Open Scope N_scope.
  Definition stop_guard:=match YeC with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition stop_arm:prog 64:=match YeC with If _ a _=>a|_=>panLang.Skip end.
Definition step_arm:prog 64:=match YeC with If _ _ b=>b|_=>panLang.Skip end.
Lemma step_shape:YeC=If stop_guard stop_arm step_arm/\stop_arm=Assign Local(strlit "done") (panLang.Const(n2w 1)) /\ stop_guard=panLang.Cmp NotEqual(Ybb(strlit "cur_cont")32) (panLang.Const(n2w 0)).
Proof. repeat split;reflexivity. Qed.
Lemma done_guard {F} (s:state 64 F)v:YmL s ->eval(YaX s)stop_guard=Some v ->v=ValWord(n2w 1).
Proof.
intros(rec&Cur&Cell)V;rewrite(proj2(proj2 step_shape))in V.
assert(A:eval(YaX s)(YfH(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply YdJ;exact Cur).
assert(Ld:forall w,eval(YaX s)(Ybb(strlit "cur_cont")32)=Some w ->w=ValWord(n2w 1)).
{ intros w L;unfold Ybb in L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f]in L.
destruct(is_wf_shape _ _)in L;try discriminate L;destruct(classical_dec _)in L;try discriminate L.
injection L as<-;change(Val(Yl s rec 32)=ValWord(n2w 1));rewrite Cell;reflexivity. }
cbn[eval]in V;destruct(eval(YaX s)(Ybb(strlit "cur_cont")32))as[w|]eqn:L;[|discriminate V].
rewrite(Ld w eq_refl)in V;injection V as<-;reflexivity.
Qed.
Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. intro E;injection E;auto. Qed.
Lemma one_on:negb(bool_decide((n2w 1:word 64)=n2w 0))=true.
Proof. destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Z;[exfalso;apply bool_decide_spec in Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma select_steps:YE(If stop_guard stop_arm step_arm)+YE(Assign Local(strlit "done")(panLang.Const(n2w 1)))<=28.
Proof. vm_compute;discriminate. Qed.
Lemma set_room {F} (s:state 64 F)k v:room(set_var k v s)=room s/\(has_heap s ->has_heap(set_var k v s)).
Proof. split;[reflexivity|intro H;exact H]. Qed.
Lemma arm_paid {F} C(s:state 64 F):has_heap s ->Yd8 C s(Assign Local(strlit "done")(panLang.Const(n2w 1))) (YE(Assign Local(strlit "done")(panLang.Const(n2w 1)))).
Proof.
intros H r t k E Nt W;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite YaR in W;cbn[work_layer]in W;injection W as<-.
destruct(is_valid_value _ _ _)in E;injection E as<- <-.
- destruct(set_room s(strlit "done")(Val(panSem.Word(n2w 1))))as(R&K);split;[cbn[owed resumes];repeat match goal with|-context[room ?u]=>lazymatch u with s=>fail|_=>change(room u)with(room s)end end;lia|intros _;exact(K H)].
- split;[cbn[owed resumes];lia|discriminate].
Qed.
Lemma done_select {F} C(s:state 64 F):YmL s ->has_heap s ->Yd8 C(YaX s)YeC 28.
Proof.
intros D H r t k E Nt W;destruct step_shape as(Sh&Arm&_);rewrite Sh in E,W;pose proof select_steps as Few.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W.
destruct(eval(YaX s)stop_guard)as[v|]eqn:V.
- pose proof(done_guard s v D V)as Ev;subst v;cbn[ValWord]in E,W;rewrite one_on in E,W;cbn iota beta in E,W.
rewrite<-?YaR in W;rewrite Arm in E,W.
destruct(YaB YE(Assign Local(strlit "done")(panLang.Const(n2w 1)))(YaX s))as[j J];rewrite J in W.
rewrite Arm in Few;assert(Wk:YE(If stop_guard(Assign Local(strlit "done")(panLang.Const(n2w 1)))step_arm)+j=k)by exact(same_some _ _ W);clear W;subst k.
destruct(arm_paid C(YaX s)(proj2(set_room s(strlit "done")(ValWord(n2w 0)))H)_ _ _ E Nt J)as(X&Y).
split;[lia|exact Y].
- injection E as<- <-;injection W as<-;split;[cbn[owed resumes];lia|discriminate].
Qed.
Definition done_round:N:=Eval vm_compute in 28+revert_exit_flat.
Definition done_exit:N:=Eval vm_compute in 2+(1+done_round).
Print done_exit.
Definition done_rounds {F} C(start:state 64 F)b:=forall s,reached QG.entry_call start YR s ->YmL s ->mapped s ->has_heap s ->Yd8 C s YR b.
Theorem done_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->covered_starts(fun _ _ s0 k=>done_rounds lean_rate(set_clock k s0)done_exit).
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _ Given(Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ Q5C.hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At Dw M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq QdYD.witness_rate YR s(QfH.Ybp Q5C.hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
pose proof(YEk _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya0 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdM _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya0 YR s)new_given).
{ constructor;[|exact G].
refine(YdM _ _ "incorporate_child_on_success" YJq scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya0 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdM _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya0 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq YeC Ybo) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YeC Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+done_round)eq_refl _).
refine(YRG _ s 28 revert_exit_flat _(proj1 M)M H _ _ _ _).
- vm_compute;discriminate.
- vm_compute;discriminate.
- exact(done_select lean_rate s Dw H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qejj.
Module Qejk.
Import QtQ QlP Qc0 QZ Qat.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qc0.
Import Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBB QCL QpI Qlt QN Qat QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 Qag Qaf QY Qah QQ QZ QaT QDz QeJ Qu8 QdB QWh Qchs QtQ QOc Q99 QlP Qw1 Qau Qac Qoq QcnY QUZ QT2 Qg8 QMJ QlL Qms.
Import Q9y.
Import Qc0 Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBB QCL QpI Qlt QN Qat Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 QWh Qag Qaf QY Qah QQ QZ Qw1 QlP QaT QDz QeJ QOc Qu8 Qba QTX QtQ.
Import QtQ QlP Qc0 QZ Qat.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qc0.
Import Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBB QCL QpI Qlt QN Qat QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 Qag Qaf QY Qah QQ QZ QaT QDz QeJ Qu8 QdB QWh Qchs QtQ QOc Q99 QlP Qw1 Qau Qac Qoq QcnY QUZ QT2 Qg8 QMJ QlL Qms.
Import Q9y.
Import Qc0 Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBB QCL QpI Qlt QN Qat Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 QWh Qag Qaf QY Qah QQ QZ Qw1 QlP QaT QDz QeJ QOc Qu8 Qba QTX QtQ.
Import Q9y.
Import Qc0 Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBB QCL QpI Qlt QN Qat Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 QWh Qag Qaf QY Qah QQ QZ Qw1 QlP QaT QDz QeJ QOc QtQ QlL QMJ QUZ Qcnf.
Import Q0S Qc5q Qw1 QcnN QcnP Qd0Z Qcnj QdPG QdPH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YeJ en ->reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdS start sys bs arr ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlC en dir ->YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->Yom tailfin en tx packet ->YpO(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->Yo5 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfh owns lo bs arr buf a) ->let Q:=You z0 h0 bs prior in YhU z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,YxG bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->Yt8 z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycd Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\YdG en dir(YiS c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->Ye7 b bs arr/\Yb8 b tx/\ YSS sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) -> (forall b q c len,Yj b=Yj en ->target_clear sys bs tx arr q ->YV q c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) ->QdWs.YlBB b s tx/\exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Yba en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya6 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k R Piece);lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YOY z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->YdG b dir(YiS c l)).
{ intros c l J;exact(YXX en b dir(YiS c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat ReadsB). }
destruct(Yiz4 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words QClear ReadsAll(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece) (fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>YVW b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as(Finished0&_).
split.
{ clear -Fe Finished0.
destruct Finished0 as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yj s=Yj last)by exact(eq_trans Fe Eq).
exists mid,(Yq outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yl(Yj s)tx 32=panSem.Word(Yq outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yl(Yj s)(Yq outer)24=Yl mid(Yq outer)24);rewrite Fin.
exact(QdWs.YlBA mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
}
pose proof(Yiz9 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yd5 z0 en b bs tx Frame(Ycg z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycd Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(YktD start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbJ _ _ _ _ SysS)Dom0)(eq_trans(QTX.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))).
Qed.
End Qejk.
Module Qejl.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN QG QAN QfQ Qcz QbV QaT QDz QdB Qchs QOc Q99 Qau Qms.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN Qau QG QAN QfQ Qcz QbV QaT QDz QOc.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN QG QAN QfQ Qcz QbV QaT QDz QdB Qchs QOc Q99 Qau Qms.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN Qau QG QAN QfQ Qcz QbV QaT QDz QOc.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN Qau QG QAN QfQ Qcz QbV QaT QDz QOc Qcnf.
Import Q0S Qc5q Qaw Qd0Z Qd0d Qcnj Qejk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas o ->reached Yas o body sys ->reached body sys YeJ inc ->YjXg start sys o inc inc packet bs pl rows n bo arr ->reached Yba inc Ybs b ->Yj b=Yj inc ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx,QdWs.YlBB b s tx/\exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&z0&h0&previous&prior&oldOwn&oldTx&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41&F42&F43&F44&F45&F46&F47&F48&F49&F50&F51&F52&F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx D(Yac _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End Qejl.
Module Qejm.
  Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QCN.
Import QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln QWW QVZ QXX QMg QXF QYQ Q6R.
Import QTt Q3z Q3y QdB Qchs Q99 QcnQ Qac Qoq Qcnb Q4o Qciu Qcis QT2 Qcnc QXH Q3P Qms Q4g Qu8 QsN Q9y.
Import QZQ Qa8.
Import Qu4 QIN QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB QRR Qvu QBB QCL QpI Qlt QN Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 Q65 Qag Qaf QY Qah QQ Qbh QZ QaT Qbl QDz QeJ QOc QtQ QlL QQX QWd QMJ QUZ Qcnf Qcng.
Import Qcng Q0S Qcnk QcnM Qc5q QcnN QcnP Qd0Y Q5h Qd0Z Qcnj QdPx QdIw Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YeJ en ->reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdS start sys bs arr ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlC en dir ->YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->Yom tailfin en tx packet ->YpO(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->Yo5 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfh owns lo bs arr buf a) ->let Q:=fun(_:word 64)(_:N)=>False in Qc3e.Yv6 en bs -> (forall b final,reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->Ye7 b bs arr/\Yb8 b tx/\ YSS sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->QdWs.YlBB b s tx/\exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Yba en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya6 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k R Piece);lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Yiz4 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)ReadsAll(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end) (fun c l(J:Q c l)=>match J with end))as(Finished0&_).
split.
{ clear -Fe Finished0.
destruct Finished0 as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yj s=Yj last)by exact(eq_trans Fe Eq).
exists mid,(Yq outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yl(Yj s)tx 32=panSem.Word(Yq outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yl(Yj s)(Yq outer)24=Yl mid(Yq outer)24);rewrite Fin.
exact(QdWs.YlBA mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
}
pose proof(Yiz9 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:Qc3e.Yv6 b bs)by exact(Qc3e.YhRp en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(YaV b bs)(block_rows++[YaJ])old/\forall r,List.In r old ->YaD b h0 r).
{ pose proof Input as(_&h0&_&_&_&old&fresh&_&_&_&BlO&_&_&StrongO&_).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0&old&RowsO&ReadyO).
exact(Ykwc start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 old M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas o ->reached Yas o body sys ->reached body sys YeJ inc ->YkPz start sys o inc packet bs pl rows n bo arr ->Qc3e.Yv6 inc bs ->reached Yba inc Ybs b ->Yj b=Yj inc ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx,QdWs.YlBB b s tx/\exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v D(Yac _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer(fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End Qejm.
Module Qejn.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
Open Scope N_scope.
Import Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai Qa8 QaP Qcz Qab Qxb Qiz QzM Qaf QaM QQ QbM QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h Qcnj QdL4 QdPE QdPJ.
Import QcO Qic Qai QbS Qcz Qaf.
Import QOT.OpusSystemCutLater.
Import QdPK QdPs QdJ0 QdPu Qejl Qejm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y34.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition Ymcu(sys s:S)tx:Prop:=exists b,reached sys_body sys Ybs b/\ QdWs.YlBB b s tx.
Theorem system_seeded_from input ctxt s0 k lower sys(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->Yfx start(lower+1+1) ->reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->exists bs tx arr extra H Old,YWc s bs tx arr extra H Old/\ Ymcu sys s tx.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkwY sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&final&Seen&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yay _ _ _ _ Build)as T3.
assert(Rb:reached sys_body sys Ybs b).
{ destruct sys_seed_tail as(q&Eq&_);rewrite Eq in Seen.
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Seen(seq_left_run _ _ _))Build). }
assert(Late:lower+1+1<=clock inc)by lia.
destruct(YjaX input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(Ykwb input ctxt s0 k lower inc D U P Seeds Late First)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts&Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx&Link&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;split;[exact Seed|exists b;auto].
- destruct(Ykwa input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx&Link&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;split;[exact Seed|exists b;auto].
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->exists bs tx arr extra H Old,YWc s bs tx arr extra H Old/\ Ymcu(YdT 2 sys) (YdT 2 s)tx).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(system_seeded_from input ctxt s0(k+2)0(YdT 2 sys) (YdT 2 s)D U1 P1 Seeds Txs(Yi4 2 _ _ _ _ Root) (Yi4 2 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed&Link).
exists bs,tx,arr,extra,H,Old;split;[|exact Link];exact(YktK 2 s _ _ _ _ _ _ Seed).
Qed.
End Facts.
End Qejn.
Module Qejo.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb7 Qe4 QbS QcK QcL Qgf QuH Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai Qa8 QaP Qcz Qab QbV Qxb Qiz QzM QaM QQ QbM QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl Qdki.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QdTa.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH QcK QcL Qgf QcM Qw3 QbZ QDw.
Import IRPreSettled QdKg Qfb Qga QdJH.
Import QcM QDw.
Import List.
Import Qdkj QdVT Qdtk Qdtm Qdtn QdVL IRPreSettled.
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
Import QT QN QJ QbY QQ Qai Qc7 QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QaJ QbY Qiz Qas QHm QaM QG QT QN QJ QQ QbV Qai Qoz QTO QaP QcE Qhl Qeg Qcz Qhx Qj7 QY QBa QaH Qab Qah Qaw Qao Qfv.
Import finite_map alist.
Import QT Qq7 QQ Qai QJ QN Qau QG.
Import HostMemory.
Import Qa8 QaP Qab Qxb Qiz QzM QaM QQ QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic Qai QbS Qcz QbV QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QQ QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl Qcz QbV QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qab QdPp QdQ0 QdPo QdPq QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QuH QwR QcL QcK QeT Qdk QdQ1 QdTc QdPl.
Import QdXC IRPreSettled.
Import QdTd QdjC QdVL Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi.
Open Scope N_scope.
Import Qa8 QuH QXI.
Open Scope N_scope.
Import Qdu5 Qdu6 QehO QehP Qejd Qejc QehV QehZ Qdu7 QdkY Qeje.
  Lemma pair_clock {F}(c:N)(sys z:state 64 F):pair_at c(YdT c sys)(YdT c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(YdT c st)(Yi4 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YB QG.entry_call start(lower+1).
Hypothesis P:YA QG.entry_call start(lower+1).
Hypothesis Seeds:YbR start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_pair_at(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z,reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->reached Ybs b(While outer_guard Ycz)fh ->Yj fh=Yj b ->evaluate(While outer_guard Ycz,fh)=(None,z) ->reached Ybs b YbB z ->reached sys_body sys YbB z ->lower+1+1<=clock z ->pair_at(lower+1+1)sys z.
Proof.
intros Root0 inc b fh z1 Route Build Frame Visit Entry Loop Tail At Time.
pose proof(Yac _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(Ymcn input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route ltac:(lia))as(out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qejd.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&_&High&_&_&Dir& (owns&Tabs&Cover) &_&All).
refine(Ylk2 start sys z1 bs tx msg fence first owns h0 outer sources(lower+1+1)M(reached_trans _ _ _ _ _ _ Root0 At)Limit Floor Tabs Cover High Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
Theorem system_taken_at sys inc(b:S):reached QG.entry_call start sys_body sys ->reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_taken sys b.
Proof.
intros Root0 Route Build Frame Time.
destruct(Ymcn input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route Time)as(out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&_&_&_&_&_&_&_&_&Builder).
destruct(Builder b Build Frame)as(_&Fields&initialX&_&_&_&_&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Fields(proj1 Input)).
Qed.
End At.
Theorem system_pair_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->accounts_taken sys b) /\ (forall inc b fh z,reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->reached Ybs b(While outer_guard Ycz)fh ->Yj fh=Yj b ->evaluate(While outer_guard Ycz,fh)=(None,z) ->reached Ybs b YbB z ->reached sys_body sys YbB z ->pair_at 0 sys z)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(taken_clock 2 sys b(system_taken_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 inc)(YdT 2 b) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ Route)(Yi4 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail At.
refine(pair_clock 2 sys z(system_pair_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys) (Yi4 2 _ _ _ _ Root)(YdT 2 inc)(YdT 2 b)(YdT 2 fh)(YdT 2 z) (Yi4 2 _ _ _ _ Route)(Yi4 2 _ _ _ _ Build)Frame(Yi4 2 _ _ _ _ Visit)Entry _(Yi4 2 _ _ _ _ Tail)(Yi4 2 _ _ _ _ At) (N.le_add_l _ _))).
exact(YZ6 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End Qejo.
Module Qejp.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qak Qe4 Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
Open Scope N_scope.
Import Qaz Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM Qaf QZ QaM QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QY QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdL4 QdPE QdPJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y34.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdWt QdWs QdTa QdTb QdPK Qc6 QZ Qfy.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yaf sys YbB z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yl z tx 32=panSem.Word tab/\Yl s tx 32=panSem.Word tab/\ Yl s tab 24=Yl z tab 24.
Import QdWu QdWv.
Import words.
Import QdXg QduH.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QduG.
Local Opaque Qdu9.reserved.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem Ymcv:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->forall d,(forall z,reached sys_body(YdT 2 sys)YbB z ->room sys<=room z+d) ->Qb4.Ybr s merge_program(merge_base+merge_byte*d)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(Qejn.system_merge_seeded Ycw YeF) (Yl6 2 _ Qejo.system_pair_tables)))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &b&Rb&z&tab&Visit&Tz&Oz&Os&Same).
pose proof(reached_trans _ _ _ _ _ _ Rb Visit)as Rz.
pose proof(Yi4 2 _ _ _ _ Root)as Raised.
assert(Code:code(YdT 2 sys)=Yi)by exact(YJ _ _(proj1 M)_ _ Root).
destruct(QdQ0.Ykwe _ _ Code Rz)as(inc&b0&fh&endz&Seen&Build&Frame&Visit0&Entry&Loop&Tail& <-).
destruct(proj2(Delta(YdT 2 sys)Raised)inc b0 fh z Seen Build Frame Visit0 Entry Loop Tail Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &_&Budget&_).
change(Yl s tx 32=panSem.Word tab)in Os.
change(Yl s tab 24=Yl z tab 24)in Same.
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+128*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(QduE.merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed)as U.
pose proof(YlBF _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
pose proof(YlkW _ s _ bs tx arr others Src bw tab m M Site U Outer(conj(ex_intro _ hp(ex_intro _ old(conj T Seed)))(eq_trans Same Count)))as Paid.
intros r t j E Good W;refine(N.le_trans _ _ _(Qdu9.Ylk8 _ _ _ _ _ Paid r t j E Good W)_).
apply merge_affine;[lia|].
pose proof T as(H0&_&Hi&_).
assert(Hs:QcM.has_heap s)by(exists 0,hp;split;[exact H0|split;[apply N.le_0_l|exact Hi]]).
destruct Hs as(low&Fl);pose proof(QcM.YkVM low s Fl);lia.
Qed.
End Facts.
End Qejp.
Module Qejq.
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
Import Qau Qa8 QaP QaM QJ Qab Qxb Qiz.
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
Import Qtu Qms QzX QNr QL1 QSO QuD.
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
Import QG QN QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QG QN QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QeT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QG8 QcM QfH QdOm QdPD Qkw QkI Qgf QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPQ.
  Import QdPR QdQ1 QdkF QdXY QdXi.
  Import QT QN QJ QG Qkn Qfy QXC Qab QdIW QdPn Qc6 QcM.
Import QfH QdWp QejU QejX Qejg.
  Import QtK Qtg.
  Definition Ymcw:=Qejj.done_exit.
Definition Ymcx n:=QejS.rows_of n Ymcw 0.
Section AtPrice.
Variable frames:N.
Variable table:list(mlstring*N).
Hypothesis rows_ok:Ymcx frames=Some table.
Hypothesis runs:Yjy YDS YDp ->YI3 ->Yx9 1600000000000(Yh guestFn_run_frames)frames.
Definition system_list:list(mlstring*N):=((strlit "merge_tx_into_block",YlBu)::YrP).
Definition Ymcy:=row_price[] (Yi3 system_list)table.
Definition Ymcz:=surcharge(YmcW 0 QduH.merge_base)Ymcy(Yi3 system_list) (Ybp table)YvI.
  Variable share_zero:N.
Hypothesis share_computed:YYm Ymcz share_zero=true.
Definition Ymd0 base slope:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvI sys ->forall d,(forall z,reached YvI sys QXC.YjD z ->room sys<=room z+d) ->(forall z,reached YvI sys YbB z ->room sys<=room z+d) ->Ybv Qeh8.lean_rate YvI sys YcTE(base+slope*d)).
Section Shared.
Local Opaque Yi3 YrP row_table row_price.
  Theorem Ymd1 base slope D:Yjy YDS YDp ->YI3 ->YlBx ->Ymd0 base slope ->Qeh8.lean_rate+(slope+QduH.merge_byte)<=D ->Yx9 D YvI(share_zero+base).
Proof.
intros G Bl M B Le.
refine(Ymcb Qeh8.lean_rate D base slope QduH.merge_byte QduH.merge_base system_list table Ymcy share_zero _ B Le(some_value _ _ share_computed)).
pose proof(YkiO(Y9E FrameIterationWork.YR _ _ G)Bl)as Gr.
pose proof(QejS.YmcU frames Ymcw 1600000000000 table ltac:(vm_compute;discriminate) (runs G Bl) (Qejj.done_dear Quf.YvO Gr)G Bl rows_ok)as Lists.
refine(Ybk _ _ _(Yad _ _ Lists(Yad _ _ M(Qejp.Ymcv Qdk.Ycw QeT.YeF)))).
intros input ctxt s0 k((L&Rows) &Merge&Actual)x Rx.
assert(Gl:List.Forall(Ya0 YvI x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Yku6(Merge x Rx))|].
refine(List.Forall_impl _ _ L);intros a;exact(YkuA _ _ _ _ Rx a). }
pose proof(Rows x Rx)as Paid.
split;[exact Gl|split;[exact Paid|split]].
2:{ intros d Bound s r t j At _ E Good W;exact(Actual x s Rx At d Bound r t j E Good W). }
intros p m Q;exact(Yksd Qeh8.lean_rate YvI x[] (Yi3 system_list)table p m(YAO YvI x system_list Gl) (List.Forall_nil _)Paid Q).
Qed.
End Shared.
  Definition builder_base:N:=Eval vm_compute in Qeji.Ymcs.
Definition Ymd2:N:=Eval vm_compute in Ymcp.
Definition precise_builder:Prop:=Ymd0 builder_base Ymd2.
Theorem precise_builder_ok:precise_builder.
Proof. refine(Qeji.Ymct Qeh8.lean_rate _);vm_compute;discriminate. Qed.
Definition system_flat:=share_zero+builder_base.
Theorem system_paid rate:1724000000000<=rate ->Yjy YDS YDp ->YI3 ->YlBx ->Yx9 rate YvI system_flat.
Proof.
intros Le G Bl M.
refine(Ymd1 builder_base Ymd2 rate G Bl M precise_builder_ok _).
refine(N.le_trans _ 1724000000000 _ _ Le).
vm_compute;discriminate.
Qed.
End AtPrice.
End Qejq.
Module Qejr.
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
Import QN QT QQ QaP QJ QG QaT QkC QbY Qci Qar QaEx Qh5 Qap Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 QdJP Qdkt QiP Qdku Qdkv QcM Qei0 Qehz Qei1.
Definition Ymd3 {F} root(start:state 64 F):=forall p s,Qej5.hot p=true ->reached root start p s ->YZ s.
Lemma Ymd4 {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ymd3 QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct Qej5.hot_tables as(A1&A2&A3&A4).
refine(Yli Qej5.hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Definition Ymd5 k sh f args(q:prog 64):option N:=match args with| []=>if bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")then Some 200 else if bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")then Some 176 else Ymaj k sh f args q|_=>Ymaj k sh f args q end.
Lemma Ymd6 {F} C root(start:state 64 F)k sh f args q a b d:Ymd3 root start ->Ymd5 k sh f args q=Some d -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbY root start body a) ->floor_ok(DecCall k sh f args panLang.Skip)=true ->Ybv C root start q b ->Ybv C root start(DecCall k sh f args q) (YE(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G.
assert(W:Qei0.Ymaf root start).
{ intros p u A B;apply(S p u);[|exact B].
destruct p;try discriminate A;cbn[Qej5.hot];apply Bool.orb_true_iff;right;exact A. }
destruct args as[|x xs];[|exact(Ymak C root start _ _ _ _ _ _ _ _ W G)].
unfold Ymd5 in G.
destruct(bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new"))%bool eqn:B0.
{ apply Bool.andb_true_iff in B0 as[K F0];apply bool_decide_spec in K,F0;subst k f;injection G as<-.
apply Ymae;intros s body ls rt v z R Ms(vs&A&L&_)New.
apply S in R;[|vm_compute;reflexivity];destruct R as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Qej5.Ymbd en z v h(proj1 Ms)H New)as(H1&G1).
rewrite(Yvq z _(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Yvq s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia. }
destruct(bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new"))%bool eqn:B1.
{ apply Bool.andb_true_iff in B1 as[K F0];apply bool_decide_spec in K,F0;subst k f;injection G as<-.
apply Ymae;intros s body ls rt v z R Ms(vs&A&L&_)New.
apply S in R;[|vm_compute;reflexivity];destruct R as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Qej5.msg_new_heap en z v h(proj1 Ms)H New)as(H1&G1).
rewrite(Yvq z _(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Yvq s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia. }
exact(Ymak C root start _ _ _ _ _ _ _ _ W G).
Qed.
End Qejr.
Module Qejs.
  Import Qbs QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Import Parameters.
Import QG Qak QY Qgy QaX Qaq.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ Qhf QaJ QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qnh Qfv QfG QaG Qao.
Import Qcd Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qcf QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QdC QvO.
Import QTP Qgv.
Import ffi.
Import Qmc QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qau Qbs QN QT QJ Qag QG QY QaX Qac QaT Qaw Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QsJ QN QT QJ Qag QG QY Qac QaT Qaw Qab QaJ QNp QY2 Qb0x Qms Qxj QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qaq Qcd QaH QG Qak.
Import asm.
Import panLang.
Import Qaf QhS QbL QaM QaJ QaH.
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
Import QG.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import Qnh Qfv QfG Qcd.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcd QaH QG.
Import asm.
Import QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb7 QhS QaH.
Import Qaq QbL.
Import Qcd.
Import Qaa Qbs QN QT QJ Qaf Qag QG QY QaX Qac QaT Qaw QZ QaJ Qab Qau QsJ Qnh Qfv QfG Qas.
Import ffi.
Import QY QaX QaT Qaw QZ.
Import Qab Qau.
Import QLe QNp.
Import Qag Qac Qas.
Import Qaq Qcd QaH Qak QhS QbL QaM QN QT QJ Qaf QG Qb0z QcCk QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Qaf.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL Qfv Qcd.
Import extra.
Import option.
Import list.
Import QZ Qnh QfG.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt8 QqP QG Qaw Qab QZ Qiz Qas QN QT QaX Qj5 QJ Qaf Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu Qaq QzD QcT0 Qa3 Qf3 QcE Qb7 Qaw Qfa QAA QcT4 QcoB Qcy4 QaX QY7 QJc Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu Qaq QY QzD QcT0 Qac Qa3 Qf3 Qaw Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QbS QAA.
Import Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QY QzD QcT0 Qac Qa3 Qf3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcL Qdk QeT QcK Qb7 QcE QAA Q4l QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS Qaa QcF QVh Qak Qag Qaq QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qaf QjX Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QcxU QcxS QcxY QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS Qaa QcF QVh Qak Qag Qaq QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qaf QjX Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QaJ QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS Qaa QcF QVh Qak Qag Qaq QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH QfG QyC Qac QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Import HostMemory.
Import QdC Qao.
Import alignment.
Import QcvO Q2V QQR QwE QWk Q3B Qxj QclO Q1l Qclj Qaf QjX.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QY7 QaJ QfG QaH QaX Qcz9 QbS.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qaw QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QZ QT QKZ Qaa Qao QaG Qac QJ Qab QY QN QG QGf QJM Qag Qcf QcF Qxj Qaf QF9 Qaq QjN Qkm.
Import SiteTracker Qpf Qjr QbM.
Import QKO QgO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdC Qaf Qaq QJ QN Qak QBw Qa6p Qa2j QaA3 QdaY QjX Qjz QacV QdaD Qaa.
Import Qhz QtJ Qoa QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcd QaH QG Qak.
Import asm.
Import Qaf QhS QaM QaX QZ Qa3 Qa6 Qbb QbL Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qaw QcE Qb7 Qa4.
Import QY QJ QaH Qex Qa3.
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
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qaa QdC Qab QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu Qaq QY QzD QcT0 Qac Qa3 Qf3 QcE Qb7 Qaw Qfa QAA QcT4 QcoB Qcy4 QaX QJc.
Import QcT7 QcO IRBackCapBuilderShift QKy Qcz9 Q33 Qnh.
Import QdaD QdaZ QeiA Qdwd QeiE QeiG Qeim.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Theorem prologue_pairs_at(en:T):code en=Yi -> (forall c x args,reached prologue en c x ->YN c(strlit "run_precompile")args ->frame_values x) ->Qdbt.pairs_ok prologue en.
Proof.
intros C Values.
refine(Qdbt.pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOR)as ->by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply Qdbt.route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
Theorem covered_start_pairs:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->let start:=set_clock k s0 in forall sys x entry,reached QG.entry_call start Yaf sys ->reached Yaf sys Yce x ->reached Yce x Yh3 entry ->Yj entry=Yj x ->Qdbt.pairs_ok Yh3 entry).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YeF(Yad _ _ YmbE Qeis.YmbO))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(Yf6(set_clock k s0)M Base(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycm QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Top At0)as At.
pose proof(Yay _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(Qdbu.start_pairs entry(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(reached_trans _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(reached_trans _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(Ykjk 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(Yay _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdMZ panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(YiC _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiQ4 input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YF x child ->Yl u child 112=panSem.Word m ->~YiQ u m ->YfuD u).
{ intros child m Ac Hm Busy;unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(Ymb9 input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjRM _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(Ylmh start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(YmbH input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YTc input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yl p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yl;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(prologue_pairs_at u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yl u q i=Yl x q i)by(intros;unfold Yl;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(YmbB input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia) (eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yl v ev' i=Yl x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yl;apply Kept;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yl x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybn in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End Qejs.
Module Qejt.
  Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QG Qak Qgy QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qfv QfG Qao.
Import Qcd Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qau Qbs QN QT QJ QG QaX QaT Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QsJ QN QT QJ QG QaT Qab QNp QY2 Qb0x Qms Qxj QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import panLang.
Import QhS QbL QaM QaH.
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
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfv QfG Qcd.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcd QaH QG.
Import asm.
Import QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhS QaH.
Import QbL.
Import Qcd.
Import Qbs QN QT QJ QG QaX QaT Qab Qau QsJ Qfv QfG Qas.
Import ffi.
Import QaX QaT.
Import Qab Qau.
Import QLe QNp.
Import Qas.
Import Qcd QaH Qak QhS QbL QaM QN QT QJ QG Qb0z QcCk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL Qfv Qcd.
Import extra.
Import option.
Import list.
Import QfG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt8 QqP QG Qab Qiz Qas QN QT QaX Qj5 QJ.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QY7 QJc.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcK.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc QdsM QcK Q4l QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QcxU QcxS QcxY QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QWk Q3B Qxj QclO Q1l Qclj Qfa.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QaX QY7 QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh Qak QEP QJ QGy QwE QQR Qcd QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvO Q2V QQR QwE QWk Q3B Qxj QclO Q1l Qclj.
Import QfY QcTj QJ5 Qa3.
Import Qau QcwZ QSJ QY7 QfG QaH QaX.
Import byte.
Import QlN QD5 Qqd QpN Qdu Qlf Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QEk Qas QiS QzU Qmq QKr QKs QKj QKt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QdA QT QKZ Qao QJ Qab QN QG QGf QJM QcF Qxj QjN Qkm.
Import SiteTracker Qpf QbM.
Import QKO Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QBw Qa2j QdaY Qjz QacV.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH Qcd QG.
Import SourceSemantics.
Import Qak QbL.
Import list.
Import Parameters.
Import QG Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 Qfa QcT4 QcoB Qcy4 QaX QJc.
Import QcT7 QcO IRBackCapBuilderShift QKy.
Import QdaZ QeiA QeiE QeiG Qeim.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
Import Qejs.
  Theorem transaction_pairs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys s en,reached QG.entry_call start Yaf sys ->reached Yaf sys Yce s ->reached Yce s Yh3 en ->Yj en=Yj s ->Qdbt.pairs_ok Yh3 en).
Proof.
refine(YWT 3 _ _ covered_start_pairs _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(YxA 3 _ _ _ _ H1)(YxA 3 _ _ _ _ H2)(YxA 3 _ _ _ _ H3)Same(raised 3 e)(YxA 3 _ _ _ _ Re)).
Qed.
End Qejt.
Module Qeju.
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
Import Qxw Qbgh QzT QbjD Qas Qcu Qao Qa3 Qbs Qui QlD Qv8 QHR Qab QT QJ QcQH QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQI QN QaT.
Import words alignment.
Import QcQH QT Qcu Qao QJ QcQR QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit QN QT QJ QaM Qc7 Qav QaX Qhf QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qas QT QJ Qab QN QaT Qao Qa8 Qau Qba9.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QT Q7S Qcu Qao QJ Qab QcWm QcWi Q64 QcWl QcQj QcQn QN Qa3 Qbs QjN Qcoo Qcom.
Import SiteTracker QbRC Qxw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcom QaP Qao QRo QFg QeL QsL Qab.
Import QPP Qh8 QzF Qui QdKk Qbz Qa4 QaR QaH Qbq Qu5.
Import Qkw Qtg QdKo QcL Qdk Qgf Qti QEl QN QT QJ Qcoq Qaf QbL Qfa Qtf Qlo Q8K Qav SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Local Definition Ymd7:list funname:=Eval vm_compute in grow_preparation 30(source_callees(Yh guestFn_run_precompile)).
Local Definition Ymd8(f:funname):bool:=existsb(fun g=>bool_decide(f=g))Ymd7.
Example precompile_routes:forallb(YaF union_header Ymd8)(functions guestAst)=true/\excludes_site union_header Ymd8(Yh guestFn_run_precompile)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ymd9:Ymh(Yh guestFn_run_precompile)(Yh guestFn_htab_union_into)YkfH.
Proof.
refine(Ybk _ _ _ Ycw).
intros input ctxt s0 k Facts s At en r t j Inside;exfalso.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct precompile_routes as(R1&R2).
pose proof(YaU _ _ R1 _ _ _ _(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)R2 Inside)as No;discriminate No.
Qed.
End Qeju.
Module Qejv.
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
Import List.
Import QJ QcM Qfb Qga QdkF Qkz Qnf QdkT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QejN QdOj.
Definition YmdA:=Eval vm_compute in match rollback_quote warm_body with Some n=>n|None=>0 end.
Definition key_fee:=Eval vm_compute in match rollback_quote Ykqs with Some n=>n|None=>0 end.
Print YmdA.
Print key_fee.
Local Opaque rollback_rows awalk reef_rows reef_loops.
End Qejv.
Module Qejw.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qxb Qiz.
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
Import Qtu Qms QzX QL1 QSO QuD.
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
Import QQ QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP Qr0 QaR.
Import QaX Q4l QVe Qb11 QdOi QdOj.
Open Scope N_scope.
  Import QdjS QdkF QcM.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
End Loops.
End Qejw.
Module Qejx.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Open Scope N_scope.
Import QxM QJ QBi.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX Qlx QdX Qga QcM.
Import words.
Import QGs QIH Qtk QecS.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QecV.
Local Opaque grow YhZ YbW known YeL.
Import QMY QecX.
Import ListNotations.
  Definition better:=(strlit "decode_account_from_leaf",Qdrp.leaf_cost)::List.app Ykz[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",QdYQ.leaf_steps)].
Definition better_fee:=Eval vm_compute in match grow 1600000000000(known(YbW better)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Print better_fee.
Lemma better_ok:grow 1600000000000(known(YbW better)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)=Some better_fee.
Proof. vm_cast_no_check(eq_refl(Some better_fee)). Qed.
Lemma better_entry {F} root(start:state 64 F):List.Forall(Ya0 root start)extras ->Ycf 1600000000000 root start(strlit "ws_get_account_optional",([top],better_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
assert(B:List.Forall(Ya0 root start)better).
{ unfold extras in G;apply List.Forall_app in G as[M0 E0].
unfold better;constructor.
{ refine(YdM _ _ "decode_account_from_leaf" _ _ _(Ydy _ _ _ _(Qdrp.account_price(F:=F))));vm_compute;reflexivity. }
apply List.Forall_app;split;[exact M0|].
constructor;[exact(List.Forall_inv E0)|]. constructor;[|constructor].
refine(YdM root start "ws_account_leaf" _ QdYQ.leaf_steps _(Ydy _ _ _ _(QdYQ.Y5W F)));vm_compute;reflexivity. }
exact(grow_ok 1600000000000 _ _ root start(Yh9 root start better B) (YiU root start)100%nat _[]_ s better_ok R M H(knows_none F s)).
Qed.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
  Definition base_names:=(strlit "record_pre_state_read",[top])::(strlit "warm_address",[top])::(List.firstn 6 auth_names++List.map(fun f=>(strlit f,tops f)) ["jset";"set_account";"destroy_account";"modify_state_commit"])%list.
Definition base_plan:=YeL 1600000000000(known(YbW extras)sharp_rows)Yez 200 base_names[(strlit "destroy_storage",([top],8000000000000));(strlit "htab_set",([top;top;top],QSF.Ynk));(strlit "get_code",([top;top],QegW.code_price));(strlit "ws_get_account_optional",([top],better_fee))].
  Definition base_rates:list YbP:=Eval vm_compute in base_plan.
Lemma base_rates_ok:base_plan=base_rates.
Proof. vm_cast_no_check(eq_refl base_rates). Qed.
Definition base_walk:=walk 1600000000000(known(YbW extras)sharp_rows)Yez base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk Qdx2.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk Qdx2.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in Qdx2.YlnY+(84+(tail_price-1600000000000*32)).
Definition nonce_row:N:=Eval vm_compute in Qdx2.YlnZ+(account_price+(1+(copy_flat+(nonce_price-1600000000000*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk 1600000000000(known(YbW extras)sharp_rows)Yez auth_rates 200[].
Import QcM Qkw QdhE QkI.
Definition auth_byte:N:=1600000000000.
Lemma tail_checked:base_walk Qdx2.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk Qdx2.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QGY.YwD YRc Qdx2.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaN YRc(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End Qejx.
Module Qejy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qu2 Qag Qck Qao QbJ3 QbJ0 QxB QY QJ Qaf QG QcF QbEp QN QT QbEq Qac Qaw QFg QaEy QBI Q5O Q1K QbOc Qca QZT Q6n QaH.
Import finite_map alist.
Import asm.
Import HostMemory.
Import Qau Qa8 QaP QaM QY QJ Qab Qac Qxb Qiz Qaf.
Import words alignment.
Import lemmas.
Import extra.
Import SourceSemantics.
Import Qtu Qms QzX Qaw QL1 Qag QSO QuD QbS QaJ QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QaM QcO QJ Qab Qaw Qac Qtu Q7K QIg QCd QuD QUJ Qfa.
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
Import Qbs QaP QdB QaT Qau ProtectedGlobal Qaw QaM QEm QHm Qiz SiteTracker QbL Qag QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QeT QcE Qb7 QbS QUJ QdOi QdOj Qegd Qege Qegk Qegm Qbd3 QSu Qas QT Qav Qao QJ QN Qbd5 Qac QY Qaf Qab QCI Qbd4 QG QaJ QbS6 QbM.
Import QbS5 ReachKey Q0h.
Import Parameters.
Import QY5 QlN Q0P Q1L.
Import Qaf Q0O QZn QYq Q1d QPb Qg7 Qbm QaT Q1I QSK QFa Qss QS9 QN5 Qa6 Qlf Qau QI2 QT QbM Qbz Qac Qab QY6 Qmq Q1Q QY Qas Qag Qao QJ QyJ Qpf QN QG Q13 QX5 QUr Q2e Q2d Q2c QyE.
Import QNi QaM SiteTracker Qth QdA.
Import Qav.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import SourceSemantics.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qqd QdA Qao Qbz QlN Qsl Qsk Qr2 Qsm.
Import Qh6 QgO Qlm.
Import BBCopy QaJ.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas FrameIterationWork Qa4 QaR QaH QJ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QcB QbS QN QG Qa3.
Import Qqn QcO QfY Qou Qhn Qbq Qac QT Qrz Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG QaJ.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import QT Qag Qca Qcf Qck QiS Qjf Qn3 QmG Qol QbM QaH Qac Qbm Qm3 Qjz Qnr Qaf QY Qnw Qaw.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import QrU Qr4 QrS Qqs QuA Qb7 Qtf Qfa Qmx.
Import QcF Qlm QcK QcL Qdk QeT QcE QvD Qu0 Qvm.
Import IRBackCapBuilderShift QgO Qh6.
Import Qv6.
Import QdA Qas FrameIterationWork Qbz QJ Qab Qwk QfY QN QG.
Import Qvv Qt3 QyE QAY Qyb Qav QmS QuT QE0.
Import byte.
Import QD5 QpN Qdu QBp QwY Qbs QEk QzU Qmq QKr QKs QKj QKt Qqf QGf QJM Qxj Qpf.
Import QKO MessageFields.
Import Qa6 QFV QKZ QjN QF9 QiP QLT QaM Qgn Qss QFZ QyJ.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import Qqd QlN Qsl Qsk Qr2 Qsm Qrr QoV Qq8 QoQ Qok Qlr Qnt QhQ Qha QoF Qrb Qp1 Qqn Qou Qrz Qao.
Import SiteTracker QdL Qcu QaX.
Import Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG QaJ Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn QT Qag Qca Qcf QiS Qjf Qn3 QmG Qol QbM QaH Qac Qbm Qm3 Qjz Qnr Qaf QY Qnw Qaw.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
Import QrU Qr4 QrS Qqs QuA Qb7 Qtf Qfa Qmx QcF Qlm QcK QcL Qdk QeT QcE.
Import QvD Qu0 Qvm IRBackCapBuilderShift.
Import QgO Qh6 Qv6 QdA Qas.
Import FrameIterationWork Qbz.
Import QJ Qab Qwk QfY QN QG Qlf Qau Qvv Qt3 Qck Qkm.
Import QBw Qyb QmS Qth QuT Qav.
Import ListNotations.
Import QgO Qqf Qkz QcM QiX QBw Qth.
Import Qegd Qegm QbQQ QcSk QbOc Q6n QbJ3 QbJ0 QnJ.
Import IRBackCapBuilderShift QcK QcL Qdk QeT QW3.
Import QcSr QaEy QbJ3 QcSk QBI Qck Qvm.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition YmdB:list funname:=Eval vm_compute in Yn3 deleg.
Example insert_scopes:excludes_site set_mark(in_list YmdB)deleg=true/\set_mark setb=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YmdC {F}(s u:state 64 F):code s=Yi ->Yfif deleg s ->reached deleg s setb u ->set_ok u.
Proof.
intros C Lay At;destruct insert_scopes as(K1&K2);destruct own_checked as(K3&_).
destruct(YnS[strlit "htab_set"]set_mark(in_list YmdB)ltac:(vm_compute;reflexivity)deleg s setb u C K1 At K2)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Lay c x(strlit "htab_set")args b ls rt L Here ltac:(vm_compute;reflexivity)En)as Rd.
destruct(bool_decide(strlit "htab_set"=strlit "htab_del"))eqn:Bd in Rd;[apply bool_decide_spec in Bd;discriminate Bd|];clear Bd.
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ L).
assert(Eb:b=setb)by(pose proof(Qcf.entry_body _ _ _ _ _ _ Cx En)as Eb;first[exact Eb|exact(eq_sym Eb)]);subst b.
rewrite(YpG setb(set_locals ls(dec_clock x))u K3 K2 Cx In);exact Rd.
Qed.
Theorem YmdD:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->forall s u,reached QG.entry_call(set_clock k s0)deleg s ->reached deleg s setb u ->set_ok u).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)E s u Rs Ru.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as Bs.
set(start:=set_clock k s0)in*.
destruct(Yf6 start M Bs(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(Ylyy start s(proj1 M)Rs)as(depth&Rd&Tail).
destruct(Yg3R start depth(proj1 M)Rd)as(prep&Rp&Rpd&Same).
pose proof(late_everywhere 3 s0 k E)as Late.
assert(Ts:3<=clock depth)by exact(late_start _ _ _(Late _ depth Rd)).
pose proof(Yay _ _ _ _ Rpd)as Tp.
assert(Ck:clock depth<=k)by(pose proof(Yay _ _ _ _ Rd)as X;exact X).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_&Auth&_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(YwI input ctxt s0 k(0+1+1)D U1 P1 Seeds1)as Systems1.
destruct(YlyT input ctxt s0 k depth(0+1)D U1 P1(Ylyn input ctxt s0 k(0+1)D U1 P1 Rest) (fun x msg Rx Tx Nx=>YlyU input ctxt s0 k(0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx)Rd ltac:(lia))as(ev&msg&te&Active&Frame&Cm&Cases).
pose proof(path_mapped _ _ _ _ M Rd)as Md.
assert(Cells:Yd9 ev)by(apply Ylw;rewrite<-(proj2 Md);apply(Qbm.Ycn depth ev _ Md Frame);[lia|reflexivity|lia|reflexivity]).
destruct(Yf9z depth s ev msg Md Active Cells Cm Tail)as(te' &count&Te&Count&Pos).
destruct Cases as[(_&_&Ct&Zero)|((Sized&_&Ct&_) &_)].
{ exfalso;rewrite Ct in Te;injection Te as<-;rewrite Zero in Count;injection Count as<-;exact(Pos eq_refl). }
assert(Low:scratchStart<=w2n ev)by exact(proj1 Frame).
assert(Raw:YiP0 depth).
{ refine(proj1 Auth prep depth Rp(N.le_0_l _)Rpd Same _).
pose proof(Late _ prep Rp)as X;destruct(evaluate(preparation,prep))as[r9 t9]eqn:Run9;pose proof(X r9 t9 Run9)as Y;cbn[snd];lia. }
destruct(Raw ev msg te' count Active Low(proj1 Cells)Cm Sized Te Count Pos s Tail)as(Recipient&Inputs).
assert(Dom:memaddrs depth(ev+n2w 112)%w)by(rewrite(proj2 Md);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yfzg depth s ev msg Md Active Dom Cm Tail Recipient)as Seed.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ depth _ _(proj1 Md)depth_keeps_active Tail))Active)as Active1.
pose proof(YiPX start depth 0 M Bs U0 P0 Rd(N.le_0_l _))as Arena.
pose proof(Yfio input ctxt s0 k s D Rs(YiOx input ctxt s0 k s ev D Rs Active1 Low(proj1 Cells) (fun v V=>Ybqq start depth v Yws M Bs Rd Arena(reached_trans _ _ _ _ _ _ Tail V)eq_refl)Seed Inputs))as Tables.
exact(YmdC s u(YJ _ _(proj1 M)_ _ Rs)Tables Ru).
Qed.
Theorem YmdE:covered_starts(fun _ _ s0 k=>forall s u,reached QG.entry_call(set_clock k s0)deleg s ->reached deleg s setb u ->set_ok u).
Proof.
refine(YWT 3 _ _ YmdD _).
intros input ctxt s0 k Cm All s u Rs Ru.
destruct(All(raised 3 s)(raised 3 u)(YxA 3 _ _ _ _ Rs)(YxA 3 _ _ _ _ Ru))as(hp&r&X).
destruct X as(A&B&C&E&G);exists hp,r;split;[exact A|split;[exact B|split;[exact C|split;[exact E|]]]].
exact(QVU.YyS(raised 3 u)u hp r eq_refl G).
Qed.
End Qejy.
Module Qejz.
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
Import QaR Qe7 QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh Qga Qc6 QcM Qw3 QJ Qav.
Import alist.
Import QiX.
Import Qrk QnJ Qau Qkz Qmx Qqf Qav QbY QiX Qfb QSF QW3 Qejy.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qav QT QN QbY QdX QcM Qkz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition YmdF(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))f _=>negb(Yd0 tag evm_tag||YlKM f) |_=>false end.
Example YkLv:forallb(YaF YmdF(in_list YmdB))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example inner_root:excludes_site YmdF(in_list YmdB)deleg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_edge {F} p(s:state 64 F)q u:code s=Yi ->YmdF p=false ->child_run p s q u ->alive(fst(evaluate(p,s)))=true ->alive(fst(evaluate(q,u)))=true \/excludes_site set_mark YlKM q=true.
Proof.
intros C Safe Edge;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0);unfold set_var;destruct(evaluate(p,_));auto.
- destruct(evaluate(p,s))as[[[]|]z];cbn;auto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct(YlKM f)eqn:Off.
{ intros;right;exact(YeP _ _ set_closed s f args body ls rt C H Off). }
destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[| | | |v|tag exn|ev]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity| |discriminate 1|intros;left;reflexivity].
destruct kind as[[dst[[label[key h]]|]]|];try solve[intro A;left;exact A].
cbn[YmdF]in Safe;rewrite Off,Bool.orb_false_r in Safe.
apply Bool.negb_false_iff in Safe.
destruct(Ydr label evm_tag);[subst label|discriminate].
destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst;intros;left;reflexivity|].
intro A;left;exact A.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity|intro A;left;exact A|discriminate 1|intros;left;reflexivity].
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[]|]z];cbn;auto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2;destruct H3 as[->| ->];auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem insertion_alive {F}(s u:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->reached deleg s setb u ->alive(fst(evaluate(setb,u)))=true.
Proof.
intros Code Al At.
assert(I:forall p v,reached deleg s p v ->alive(fst(evaluate(p,v)))=true \/excludes_site set_mark YlKM p=true).
{ intros p v R;induction R as[|a x b y R IH Edge];[left;exact Al|].
pose proof(YJ _ _ Code _ _ R)as C.
destruct IH as[A|X].
- exact(insert_edge _ _ _ _ C(YaU _ _ YkLv _ _ _ _ Code inner_root R)Edge A).
- right;exact(YAN _ _ set_closed _ _ _ _ C Edge X). }
destruct(I _ _ At)as[A|X];[exact A|].
vm_compute in X;discriminate.
Qed.
Definition ready_row:YbP:=(strlit "htab_set",([top;top;top],Ynk)).
Theorem YmdG {F} C(s:state 64 F):12<=C ->code s=Yi ->alive(fst(evaluate(deleg,s)))=true -> (forall u,reached deleg s setb u ->set_ok u) ->Ycf C deleg s ready_row.
Proof.
intros Rate Code Al Ok ps body sh D u vs At M H Lo Sh _ r t k E Nt W;cbn[fst snd ready_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
assert(Au:alive r=true)by exact(eq_trans(f_equal(fun q=>alive(fst q))(eq_sym E))(insertion_alive s u Code Al At)).
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok u At)as(hp&q&Rd).
assert(X:YcD C u setb Ynk).
{ refine(YkcP C u hp q _ Rate Rd H _);rewrite Lo;reflexivity. }
destruct(X r t k E Nt W Au)as[Y Z].
unfold owed;rewrite(YkZZ r Au);exact(conj Y(fun _=>Z)).
Qed.
End Qejz.
Module Qek0.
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
Import QG QgV Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ QY.
Open Scope N_scope.
Import QJ QY QBi.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QcK QcL Qtk QecS.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QecV.
Local Opaque grow YhZ YbW known YeL.
Import QMY QdX8 QecX.
Import ListNotations.
Import QcM Qkw Qtg QdU8 QdhE QdYM QdhD Qyz QkI QegY Qega Qegb Qegn Qego Qejx.
  Local Opaque Qegx.capped_rate.
Definition full:=Eval vm_compute in match auth_walk commits with Some n=>n|None=>0 end.
Definition stride:=Eval vm_compute in match auth_walk advance with Some n=>n|None=>0 end.
Definition skip_cost:=Eval vm_compute in match auth_walk panLang.Skip with Some n=>n|None=>0 end.
Definition guard:=QdX8.first_part closing.
Definition fallback_price(w:prog 64 ->option N) (pr:mlstring->option N)f b:=match w b with Some n=>Some n|None=>if floor_ok b then pr f else None end.
Lemma fallback_sound {F} (start:state 64 F)root C w pr: (forall p n,w p=Some n ->Ybv C root start p n) ->YhX root start pr ->forall f ps b rt a,FLOOKUP Yi f=Some(ps,(b,rt)) ->fallback_price w pr f b=Some a ->Ybv C root start b a.
Proof.
intros P Env f ps b rt a L U;unfold fallback_price in U.
destruct(w b)eqn:Wb.
- injection U as<-;exact(P _ _ Wb).
- destruct(floor_ok b)eqn:Fb;[exact(YrG C root start b a Fb(Env f ps b rt a L U))|discriminate].
Qed.
Definition callee f:=if bool_decide(f=strlit "get_code")then Some QegW.code_price else match FLOOKUP Yi f with Some(_,(b,_))=>fallback_price auth_walk(YaN YRc)f b|None=>None end.
Definition work_bytes:=Qegt.earned auth_walk(QGY.YwD YRc)callee 84 60%nat commits.
Definition earned_cost:=Eval vm_compute in match work_bytes with Some(n,_)=>n|None=>0 end.
Print earned_cost.
Definition per_commit:=Eval vm_compute in earned_cost-auth_byte*144.
Lemma bytes_checked:Qegt.earned auth_walk(QGY.YwD YRc)callee 84 60%nat commits=Some(earned_cost,144).
Proof. vm_cast_no_check(eq_refl(Some(earned_cost,144))). Qed.
Definition closing_bound:=Eval vm_compute in 1+((YE guard+N.max per_commit skip_cost)+stride).
Print full. Print per_commit. Print closing_bound.
Lemma commit_walk:auth_walk commits=Some full.
Proof. vm_cast_no_check(eq_refl(Some full)). Qed.
Lemma advance_walk:auth_walk advance=Some stride.
Proof. vm_cast_no_check(eq_refl(Some stride)). Qed.
Lemma skip_walk:auth_walk panLang.Skip=Some skip_cost.
Proof. vm_cast_no_check(eq_refl(Some skip_cost)). Qed.
Definition capped_flat:N:=Eval vm_compute in match Qegx.capped_rate(Some closing_bound)full auth_walk auth_byte YRc YlyF with Some n=>n|None=>0 end.
Print capped_flat.
Lemma capped_checked:YdY(Qegx.capped_rate(Some closing_bound)full auth_walk auth_byte YRc YlyF)capped_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque fallback_price YaN YRc Qegt.earned Qegp.earns QGY.YwD.
Definition YmdH:N:=capped_flat.
Lemma YmdI:(capped_flat<=?YmdH)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YmdJ:Ykhw ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)s ->mapped s ->has_heap s ->Qkz.YcD auth_byte s(Yh guestFn_set_delegation)YmdH).
Proof.
pose proof capped_checked as Q;intro O;refine(Ybk _ _ _(Yad _ _ Ylz1(Yad _ _ O(Yad _ _ Yl5g(Yad _ _ YlyE Qejy.YmdE)))));intros input ctxt s0 k(Count&G&Clear&Empty&Ready)s At Ms0 Hs0 r0 t0 k0 E0 Nt0 W0 A0.
assert(Al:Qkz.alive(fst(evaluate(Yh guestFn_set_delegation,s)))=true)by(rewrite E0;exact A0).
assert(P0:Yd8 auth_byte s(Yh guestFn_set_delegation)capped_flat).
2:{ destruct(P0 r0 t0 k0 E0 Nt0 W0)as[X Y];unfold owed in X;rewrite(Qkz.YkZZ _ A0)in X,Y;pose proof(proj1(N.leb_le _ _)YmdI);split;[lia|exact(Y eq_refl)]. }
revert Ms0 Hs0;clear E0 Nt0 W0 A0;intros Ms0 Hs0.
assert(Gm:List.Forall(Ya0(Yh guestFn_set_delegation)s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(Ya0(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:YhX(Yh guestFn_set_delegation)s(YaN YRc)).
{ refine(QkI.put_given _ _ _(strlit "recover_authority",YlCb) (Ykf8 _ _ _(YEk(Yh guestFn_set_delegation)s Ykz Gm))_).
refine(YdM _ _ "recover_authority" _ _ _(Ydy _ _ _ _(YlSJ _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(Ycf auth_byte(Yh guestFn_set_delegation)s)base_rates).
{ rewrite<- base_rates_ok;unfold base_plan;apply Ymm;[exact(Yh9 _ _ _ Ge)|apply YiU|].
constructor.
{ intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "destroy_storage"))=Yh guestFn_destroy_storage)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_destroy_storage)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(YrG auth_byte _ _(Yh guestFn_destroy_storage)_ ltac:(vm_compute;reflexivity)(Empty s At)sx Re M H). }
constructor.
- exact(Qejz.YmdG auth_byte s ltac:(vm_compute;discriminate)(proj1 Ms0)Al(fun u Ru=>Ready s u At Ru)).
- constructor;[|constructor;[exact(Qejx.better_entry _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(YrG auth_byte _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Ydy _ _ _ _(QegW.code_budget _))sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Ybv auth_byte(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(QiX.walk_ok auth_byte _ Yez _ _ _(Yh9 _ _ _ Ge) (YiU _ _)Rb 200%nat p[]n z W Re M H(Qfb.knows_none _ z)). }
assert(Rs:List.Forall(Ycf auth_byte(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(Qdx2.Ylnb auth_byte _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(Qdx2.Ylnc auth_byte _ _ account_price _ _ _(QGY.Y4m _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
assert(Walk:forall p n,auth_walk p=Some n ->Ybv auth_byte(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold auth_walk in W;exact(QiX.walk_ok auth_byte _ Yez _ _ _(Yh9 _ _ _ Ge) (YiU _ _)Rs 200%nat p[]n z W Re M H(Qfb.knows_none _ z)). }
refine(Qegx.capped_rate_ok(Some closing_bound)full auth_walk(Yh guestFn_set_delegation)s auth_byte YRc YlyF _ Env Walk _ _(Yel _ _ Q)s(reached_root _ _)Ms0 Hs0).
- intros b[= <-];destruct Ybl6 as(_&_&_&_&S5);rewrite S5.
refine(Qegv.paid_seq auth_byte full _ _ _ _(YE guard+N.max per_commit skip_cost)stride _(Qegv.plain _ _ _ _ _ _(Walk _ _ advance_walk))).
refine(Qegv.paid_if auth_byte full _ _ _ _ _ per_commit skip_cost _(Qegv.plain _ _ _ _ _ _(Walk _ _ skip_walk))).
refine(Qegs.settle_price auth_byte _ _ commits earned_cost 144 full _(Walk _ _ commit_walk)).
refine(Qegt.YlzD auth_walk(QGY.YwD YRc)callee 84 auth_byte _ _ Walk _ _ _ 60%nat commits earned_cost 144 bytes_checked).
+intros p n W;exact(QGY.Y4m _ _ _ Env _ _ W).
+intros f a U ps bdy rt L;unfold callee in U;destruct(bool_decide _)eqn:D.
*apply bool_decide_spec in D;subst f;injection U as<-.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:bdy=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym L))Fn). subst bdy.
exact(YrG auth_byte _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Ydy _ _ _ _(QegW.code_budget _))).
*rewrite L in U;exact(fallback_sound _ _ auth_byte auth_walk(YaN YRc)Walk Env f ps bdy rt a L U).
+intros ps body rt D;exact(Env _ _ _ _ _ D alloc_checked).
- intros z w Rz Rd;exact(Count z w(reached_trans _ _ _ _ _ _ At Rz)Rd).
Qed.
End Qek0.
