From Candidate Require Import ProofBatch0134 ProofBatch0128 ProofBatch0021 ProofBatch0095 ProofBatch0116 ProofBatch0111 ProofBatch0053 ProofBatch0118 ProofBatch0014 ProofBatch0000 ProofBatch0023 ProofBatch0133 ProofBatch0069 ProofBatch0034 ProofBatch0078 ProofBatch0076 ProofBatch0001 ProofBatch0024 ProofBatch0075 ProofBatch0046 ProofBatch0119 ProofBatch0041 ProofBatch0039 ProofBatch0012 ProofBatch0007 ProofBatch0052 ProofBatch0002 ProofBatch0061 ProofBatch0013 ProofBatch0047 ProofBatch0040 ProofBatch0090 ProofBatch0080 ProofBatch0113 ProofBatch0087 ProofBatch0006 ProofBatch0074 ProofBatch0091 ProofBatch0138 ProofBatch0142 ProofBatch0106 ProofBatch0168 ProofBatch0158 ProofBatch0055 ProofBatch0054 ProofBatch0077 ProofBatch0059 ProofBatch0060 ProofBatch0028 ProofBatch0073 ProofBatch0070 ProofBatch0056 ProofBatch0011 ProofBatch0051 ProofBatch0068 ProofBatch0044 ProofBatch0003 ProofBatch0018 ProofBatch0067 ProofBatch0029 ProofBatch0037 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0035 ProofBatch0065 ProofBatch0072 ProofBatch0020 ProofBatch0117 ProofBatch0088 ProofBatch0036 ProofBatch0025 ProofBatch0057 ProofBatch0038 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0045 ProofBatch0010 ProofBatch0004 ProofBatch0139 ProofBatch0130 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0125 ProofBatch0085 ProofBatch0135 ProofBatch0062 ProofBatch0140 ProofBatch0141 ProofBatch0146 ProofBatch0129 ProofBatch0126 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0145 ProofBatch0150 ProofBatch0151 ProofBatch0081 ProofBatch0154 ProofBatch0019 ProofBatch0120 ProofBatch0017 ProofBatch0155 ProofBatch0005 ProofBatch0082 ProofBatch0156 ProofBatch0063 ProofBatch0089 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0102 ProofBatch0096 ProofBatch0092 ProofBatch0131 ProofBatch0103 ProofBatch0104 ProofBatch0105 ProofBatch0112 ProofBatch0159 ProofBatch0153 ProofBatch0152 ProofBatch0084 ProofBatch0064 ProofBatch0144 ProofBatch0160 ProofBatch0161 ProofBatch0127 ProofBatch0097 ProofBatch0099 ProofBatch0100 ProofBatch0121 ProofBatch0124 ProofBatch0143 ProofBatch0136 ProofBatch0101 ProofBatch0132 ProofBatch0086 ProofBatch0009 ProofBatch0083 ProofBatch0015 ProofBatch0167 ProofBatch0008 ProofBatch0030 ProofBatch0157 ProofBatch0164 ProofBatch0165 ProofBatch0163 ProofBatch0122 ProofBatch0123 ProofBatch0058 ProofBatch0066 ProofBatch0162 ProofBatch0079 ProofBatch0071 ProofBatch0031 ProofBatch0033 ProofBatch0166 ProofBatch0048.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia FunctionalExtensionality.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdjR.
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
Import Qc3d QSO QbY QT QU Qaw QHL Qp9 Qt9 Qah QaJ QcHv QQ Qai QJ QoW Qab QXx QY QN QG QcHy QcI2 Qk7 Q7v Q2P QK4 Qc3c QkT QZ Qiz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUT Q6g QcGJ QcvA QSY Q2a.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdOe.
Import Qbs QFk QaP QdB Qah Qai QQ QG QN QJ QY Qae QaT Qau Qas QZ Qab QU ProtectedGlobal Qaw QT QaJ Q70 Q7f QaM QEm Qkp Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QcEq QWD QiP QcGJ QcGA Qr0 QaR.
Import QQK QaX Qbx QoW QwO Qk7 Q4l QIm Q3b QVe Qb11 Qic QdjM QdjO QdjP QdjQ QbXq QcFz.
Definition funded_count {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,Ya u(strlit "tx")tx/\priced_rows u tx/\Yl u tx 0<>panSem.Word(n2w 0) /\Yl u tx 216=panSem.Word(n2w m)).
Theorem YlTu input ctxt s0 k cut u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YmE start(cut+1) ->Yfx start(cut+1) ->Yhg start(cut+1) ->reached QG.entry_call start Yoi u ->cut+1<=clock u ->Yn u array ->funded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
destruct(Ykq9 start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjMi input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YIM start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLq start init0 M Seen)as(b3&At&ToLoop).
pose proof(Yfo start b b3(proj1 M)Rb At)as<-.
pose proof(Yay _ _ _ _ ToEn).
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(Ykq8 input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start YdI iter ->YzT iter)by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YlTr input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor&Price).
assert(Re:reached QG.entry_call start Yen e).
{ eapply reached_trans;[exact Ren|rewrite Yh84;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(Yhn2 start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;split;[exact Nu|split].
- destruct(Yhlw start en(cut+1)tx M Ren ltac:(lia)Input Name)as(_&Pre&_).
pose proof(YlTq en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
exact(YlTq e u tx old(proj1 Keys)(proj1 Ptr) (fun a _ End=>YgP0 start e u a old M Re Tail(proj1 Ptr)End(proj1(proj2 OrdE)))Pe).
- split;[|exact Field].
destruct(YlTt start u(proj1 M)Ru)as[Zero|(t&w&Tx&_&_&Tag)].
+unfold Ya in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+unfold Ya in Tx,Nu;rewrite Nu in Tx;injection Tx as<-;exact Tag.
Qed.
End QdjR.
Module QdjS.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qak Qad Qxb Qiz Qaf.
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
Import Qtu Qms QzX Qaw QL1 QSO QuD QbS.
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
Import QG QQ QaM QcO Qak QJ Qab Qaw Qtu Q7K QIg QCd QuD QUJ Qfa.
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
Import Qbs QaP QdB QQ QG QJ Qaf Qae QaT Qau Qas Qab QU Qad ProtectedGlobal Qaw QT QaM Qak QEm QHm Qiz SiteTracker QbL QqP Qxb QlD Qb2t QbY QHn QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QcGH QaX Q4l QbXp Q3b QVe Qb11 QcK QcL Qdk QeT QuH QU6 Q17 Qb2X QcE Qb7 QbS QUJ Qfj QdOf QdOg QdOi Q7c Qll QdOj.
Open Scope N_scope.
  Import QdjN QdjR.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yoi u ->0+1+1<=clock u ->Yn u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YwI input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlTu input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,Ykqg m goal YEn Yoi ->spine_slot m(strlit "nal")YZh=true ->m Yoi=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,Ykqg m goal(Yfv "al_keys")YvN ->spine_slot m(strlit "nkeys")YvN=true ->goal<>YvN ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkqC covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yoi u ->Yn u array ->Yhmw u array).
{ intros u array Ru Hp;apply(YkqD 2 start u array);refine(Rows0(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(Ykqh start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:funded_count u)by exact(Decoded(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yoi in P0.
inversion P0;subst;[exfalso;unfold Yoi in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YZh _|-_=>assert(Edge:child_run Yoi u YZh(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yoi;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(YbxG u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yyy _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&_& (p&c&ws&_&Q&_&_&Fund) &Tag&Field).
rewrite Field in Q;injection Q as<-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(Ykqh start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeW _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YekN u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
assert(Ct:funded_count u)by exact(Decoded(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n' &Nal' &Fit' &Rows').
unfold Ya in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0&Tx' &Price&Tag&_).
unfold Ya in Tx';rewrite Tx in Tx';injection Tx' as<-.
exact(YlTp u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(conj Price(conj Tag(conj Wide Slot216)))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yyy _ _ _ _ _ _ Path Slot);exact Kc.
+exact Lc.
Qed.
  Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqu(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqw(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u Ykqt s ->q<>Ykqt ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 Ykqo Ykqt)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqv(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y92 warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqx as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y92 copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqy as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y92 Ykqo Ykqt)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ykqz as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:YbY QG.entry_call start warm_body row ->YbY QG.entry_call start warm_loop(scan_cost(below(strlit "i")Ykqp)warm_body row(address_limit+1)).
Proof.
apply YkqG;[discriminate|exact(Ykr1)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold Ykqp in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(YceE(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold Ykqp;cbn[eval OPT_MMAP];pose proof(Ykr0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:YbY QG.entry_call start YZX row ->YbY QG.entry_call start copy_loop(scan_cost(below(strlit "i")Ykqq)YZX row address_limit).
Proof.
apply YkqG;[discriminate|exact(Ykr2)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nal")YZX st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykr0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:YbY QG.entry_call start Ykqs row ->YbY QG.entry_call start Ykqt(scan_cost(below(strlit "i")Ykqr)Ykqs row slot_room).
Proof.
apply YkqG;[discriminate|exact(Ykr3)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nkeys")Ykqs st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykr0 x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
End Loops.
End QdjS.
Module QdjT.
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
Import Qb4 QaR Qe7 QU Qaz QbZ QT QN QQ QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsA QcJT QdJN QdOh.
Import QdOi QdOj.
  Definition YlTv:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nal"))) (Dec(strlit "acc2")One(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 208)]);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 24)]]) (Dec(strlit "ns")One(panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 16)])) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq YkqZ(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))))).
Lemma YlTw:copy_loop=YlTv.
Proof. vm_compute;reflexivity. Qed.
Definition YlTx:N:=2*10^12.
Definition YlTy(ak k:word 64)m t a:=chain(ak+k*n2w 52)%w 52 m/\a<=1000+3000*m+9000*t.
Lemma YlTz t n:t<2^63 ->n<2^63 ->(if word_cmp asm.Less(n2w t:word 64)(n2w n)then n2w 1 else n2w 0:word 64)<>n2w 0 ->t<n.
Proof.
intros T N0 H;rewrite(QdKP.small_less t n T N0)in H;destruct(N.ltb_spec t n);[assumption|contradiction H;reflexivity].
Qed.
Theorem YlU0 F(s:state 64 F)r n:mapped s ->Ya s(strlit "i")(n2w r) ->Ya s(strlit "nal")(n2w n) ->r<=n ->n<=20000 ->Qb4.Ybr s copy_loop YlTx.
Proof.
intros M Hi Hn Le Small;rewrite YlTw.
destruct(YhsT F s[strlit "tx";strlit "al_keys";strlit "k"])as(vs&L&En).
destruct vs as[|tx[|ak[|k[|? ?]]]];try discriminate L;clear L.
refine(goes_work F Ykqc 40 YlTv s((strlit "i",ValWord(n2w r))::(strlit "nal",ValWord(n2w n))::ZIP([strlit "tx";strlit "al_keys";strlit "k"],[tx;ak;k]))YlTx(Ykqd F)M _ _).
{ intros x v u A B;cbn[assoc]in A.
destruct(Ydr x(strlit "i"))as[->|_];[injection A as<-;unfold Ya in Hi;rewrite Hi in B;injection B as<-;reflexivity|].
destruct(Ydr x(strlit "nal"))as[->|_];[injection A as<-;unfold Ya in Hn;rewrite Hn in B;injection B as<-;reflexivity|].
exact(En x v u A B). }
intros w Ws;clear M Hi Hn En Ws s;unfold YlTx;change(2*10^12)with 2000000000000.
cbn[ZIP];unfold YlTv,YkqZ,Ykqc.
destruct tx as[[tx]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(YeY(fun l _ a=>exists m t,l=[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\t<=n/\YlTy ak k m t a)).
1:{ exists 0,r;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[exact Le|split;[left;reflexivity|unfold after;lia]]]. }
intros l u a(m&t& -> &Lt&Ch&Co);pose proof(YkqI _ 52 m eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[cbv beta;unfold YlTy,after in*;lia|split;intro G;walk].
all:cbv beta;unfold YlTy in*.
all:try(apply YlTz in G;[|lia|lia]).
all:try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>match E with(strlit "j",_)::(strlit "ns",?ns)::(strlit "acc2",?acc)::_=>apply(YeY(fun l _ b=>exists m1 jj,l=(strlit "j",ValWord jj)::(strlit "ns",ns)::(strlit "acc2",acc)::[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m1)%w)] /\chain(ak+k*n2w 52)%w 52 m1/\b<=2000+3000*m1+9000*t)); [eexists m,_;split;[reflexivity|split;[exact Ch|unfold after in*;lia]]|]end end).
clear dependent a. intros l1 u1 b1(m1&jj& -> &Ch1&Co1);pose proof(YkqI _ 52 m1 eq_refl Ch1)as Top1;unfold Yg9 in Top1.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G1;walk].
all:cbv beta;try solve[nums].
all:try(lazymatch goal with S:copied[Val(Word(?x+(?y+n2w ?mm)*n2w 52)%w);_;_]_,C:chain _ 52 ?mm|- exists _ _,_=>exists(mm+1);eexists;split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]];cbn[copied]in S;let P:=fresh "P" in pose proof(YkqS _ _ S ltac:(vm_compute;discriminate))as P;replace(x+(y+n2w mm)*n2w 52)%w with(x+y*n2w 52+n2w(52*mm))%w in P by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia);apply(YkqH _ 52 mm eq_refl C P);change(2^63)with 9223372036854775808;lia end).
exists m1,(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|split;[exact Ch1|nums]]].
}
all:match goal with|- goes _ _(While _ _) (_::_::?R)_ _ _ _ _ _=>apply(YeY(fun l _ a=>exists t,l=(strlit "i",ValWord(n2w t))::(strlit "nal",ValWord(n2w n))::R/\t<=n/\a<=1000+9000*t)); [exists r;split;[reflexivity|split;[exact Le|unfold after;lia]]|]end.
all:intros ? ? ? (t& -> &Lt&Co);reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try(apply YlTz in G;[|lia|lia]);try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E _ ?a0 _ _ _ _=>apply(YeY(fun l _ b=>l=E/\b=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;try solve[nums]]]end).
all:try(exists(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|nums]]).
Qed.
End QdjT.
Module QdjU.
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
Import QG QQ QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QG QJ QaT Qau Qas Qab QU ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP Qr0 QaR.
Import QaX Q4l QVe Qb11 QmX QdOf QdOg QdOi Q7c Qll QdOj.
Open Scope N_scope.
Import QdOg QdOj QdjS.
  Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Local Definition cursor_at(st:state 64 HostMemory.HostMemory):=exists j n,Ya st(strlit "i") (n2w j) /\Ya st(strlit "nal") (n2w n) /\j<=n/\n<=address_limit.
Lemma YlU1 s:reached QG.entry_call start copy_loop s ->cursor_at s.
Proof.
refine(YkqF QG.entry_call start(below(strlit "i")Ykqq)YZX cursor_at _ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(copy_entry start M q u x R E No)as(Z&y&Ry& ->);destruct(copy_count start Counts _ Ry)as(n&H&Le).
exists 0,n;split;[exact Z|split;[|split;[lia|exact Le]]].
exact(Ykr0 y(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H).
- intros x v t r _(j&n&Hj&Hn&Le&Fit)G Nz _ Run Way.
assert(Small:n<2^63)by(unfold address_limit in Fit;change(2^63)with 9223372036854775808;lia).
assert(En:eval x Ykqq=Some(ValWord(n2w n)))by exact Hn.
assert(Wn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkLQ x(strlit "i")Ykqq j(n2w n)v Hj En ltac:(lia)ltac:(rewrite Wn;exact Small)G Nz)as Lt;rewrite Wn in Lt.
pose proof(YasX _ _ _ Ykr2(dec_clock x)(n2w j)Hj)as X;rewrite Run in X.
exists(j+1),n;split;[|split;[exact(YceE(strlit "nal")YZX x t r _(proj1(proj2 loop_shapes))Way En Run)|split;[lia|exact Fit]]].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X].
Qed.
Theorem YlU2:YbY QG.entry_call start copy_loop QdjT.YlTx.
Proof.
intros s r t k R Ms;destruct(YlU1 s R)as(j&n&Hj&Hn&Le&Fit).
exact(QdjT.YlU0 _ s j n Ms Hj Hn Le ltac:(unfold address_limit in Fit;lia)r t k).
Qed.
End Loop.
End QdjU.
Module QdjV.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsA QcJT QdJN QdOh.
  Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl"))) (DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)] (Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]))) (panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",Yfg push_price)].
Lemma YlU3:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlU4 F:@spec_ok F(strlit "memcpy") (Yfg 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S[Hx Hr].
refine(QsA.Y8m F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold YiN,Yg9;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_lst_push));[tables;[exact(YQi F)|exact(YlU4 F)]|exact YlU3|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in*;lia|apply Hr;[unfold push_price,after in*;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiN,Yg9 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Yb7 F YE log_loop log_loop_price.
Proof.
refine(Ypu F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(2421*10^18)with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(YeY(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkqI _ 8 m eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkqH _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(YeY(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End QdjV.
Module QdjW.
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
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qdy Qda QaS Qbr Qhz QtJ Qbo Qcx QeE QbH Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QCa QaS QnT QaP QU.
Import asm.
Import Q8D.
Definition YlU5(p:prog 64):=match p with|Seq panLang.Skip(DecCall nm _ _ _ _)=>bool_decide(nm=strlit "ak")|_=>false end.
Definition YlU6:=spine_route YlU5 YQy.
Definition YlU7:=fold_left YqW(map strlit["tx_is_blob";"tx_is_setcode";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"msg_new"])Ybd8.
Lemma YlU8 {F} low:@YsZ(YaK low)F YlU7.
Proof. exact(Ypn YqW(@YsZ(YaK low)F) (@YDr(YaK low)(YsV low)F)_ _(Ybd9 low)). Qed.
Lemma YlU9:unique_route YlU6 YlU5 YQy YbeW.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlUA:arena_check YlU7(before_mark YlU5 YQy)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlUB {F}(s t:state 64 F)keys n stop:mapped s ->Yn s stop ->w2n keys+52*w2n n+8<=w2n stop<=w2n Yy ->Ya s(strlit "al_keys")keys ->Ya s(strlit "nkeys")n ->follows_route YlU6 YQy s YbeW t ->Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n/\ exists h,Yn t h/\w2n keys+52*w2n n+8<=w2n h<=w2n Yy.
Proof.
intros M Hp Bound Keys Nkeys Path;pose proof(proj1 M)as C.
split;[unfold Ya;rewrite(Ym5 _ _ _ _(strlit "al_keys")s t YlU9 eq_refl C Path);exact Keys|].
split;[unfold Ya;rewrite(Ym5 _ _ _ _(strlit "nkeys")s t YlU9 eq_refl C Path);exact Nkeys|].
pose proof(YtA _ _ YlU5 _ _ s t YlU9 eq_refl C Path)as P.
destruct(YfM _ _ _ _ _ P)as(z&Run&Eq).
set(low:=w2n keys+52*w2n n+8).
assert(At:YaK low(globals s))by(exists stop;auto).
pose proof(Yps _(YsV low)_(YlU8 low)_ YlUA s z None M At Run Logic.I)as H.
pose proof(f_equal snd Eq)as G;change(globals z=globals t)in G;unfold YaK in H;rewrite G in H;exact H.
Qed.
End QdjW.
Module QdjX.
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
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN QaS Qhz QtJ QbH Qoa Qbe Qhu Qh7 Qae.
Import alignment.
Import QnT QnD QwS Qac Q8Z QaRg.
Lemma YlUC {F}(s last:state 64 F)tab m:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->w2n m+176<=w2n tab ->follows_route[binding_tail;seq_second;seq_second]YbdD s Y6P last ->YbdH last m.
Proof.
intros M Hp Base Lim Al Room Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Yl0 _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbX1 entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
pose proof(Ybd7 entry z tab(n2w 20)(n2w 64)_(proj1 M)Hp Lim eq_refl eq_refl ltac:(reflexivity)Body)as Storage.
assert(Init:YaK 0(globals entry))by(exists tab;split;[exact Hp|lia]).
pose proof(Y4W entry z _ _ 0 YbdF M Init Body(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(YbdB z tab keys nodes order(n2w 0)20 24 64 Lay Storage Top)as Back.
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>exact(proj1(YbdI st t tab keys nodes order m(YI _ _ _ _ Body M) (YaT _ _ _)Room(conj Lay H)Empty Back E))end.
Qed.
Theorem YlUD {F}(start last:state 64 F)m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y6P last ->Ya last(strlit "m")m ->YbdH last m.
Proof.
intros M Base At Msg.
destruct(YeW _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MuMsg:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(Ym5 _ _ _ _(strlit "m")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof Site as Su;rewrite(proj1 address_constructor_syntax)in Su.
pose proof(reached_child _ _ _ _ _ _ Su Edge)as Bind.
destruct(Ybw2 start v YbdD M Base eq_refl Bind)as(tab&Hp&Lo&Hi&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(YbdE,u)=(None,v) |- _=>destruct(Ybm _ _ _ _ E)as(_&G);assert(Hu:Yn u tab)by(unfold Yn in*;rewrite<-G;exact Hp);exact(YlUC v last tab m(YI _ _ _ _ E Mu)Hp Lo Hi Al(YccC start u m tab M Base Site MuMsg Hu)Tail)end.
Qed.
End QdjX.
Module QdjY.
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
Import QU QhS QaM QaX QZ Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QY Qbx Qbe Qh7.
Import alignment.
Import QwS.
Local Opaque Yi guestAst evaluate.
Import QfR Qy5 Q6s Q6A QCa Qj8 Q89 Q8Z Qac QaaQ QaaL QaaS Q9m Q9n.
Theorem YlUE {F}(start s t:state 64 F)tab m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YSr s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd1C s tab ->Ybw0 s tab ->follows_route[seq_second;seq_second]YSr s YbeW t ->Ya t(strlit "aa")tab/\Yd1C t tab/\Yl t m 40=Yl s m 40.
Proof.
intros M Base At Aa Low Table(array&n&A&Nl&Bound)Prefix.
pose proof(path_mapped _ _ _ _ M At)as Map.
assert(Heap:Ybvz YSr s tab).
{ intros v Site;destruct(Ybee start s tab M Base At Aa v Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(Ybw3 start s v hp M Base At Site Hp)))). }
rewrite(proj1 access_commands)in Prefix;destruct Prefix as(r&v& [= <-] &Reset&b&z& [= <-] &Loop&_& <-).
inversion Reset;subst;match goal with E:evaluate(Assign _ _ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
lazymatch type of Loop with child_run _ ?st _ _=>set(en:=st)in*end.
inversion Loop;subst.
assert(Reach:reached YSr s access_loop en).
{ rewrite(proj1 access_commands);eapply reached_child;[eapply reached_child;[apply reached_root|exact Reset]|apply seq_left_run]. }
lazymatch goal with E:evaluate(access_loop,en)=(None,?u) |- _=>apply(Yd1Q _ _ tab m array n Heap(Ybw4 start s tab M Base At Aa)0 en u Reach Map ltac:(apply Yat;[discriminate|exact Aa])Low Table); [apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact Nl]|apply YaT|apply N.le_0_l|exact Bound|exact E]end.
Qed.
Theorem YlUF {F}(start s u t:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->YbwI start ->reached QG.entry_call start Y6P s ->YbdH s m ->Ya s(strlit "m")m ->Ya s(strlit "aa")tab ->follows_route YbeQ Y6P s YSr u ->follows_route[seq_second;seq_second]YSr u YbeW t ->Ya t(strlit "aa")tab/\Yd1C t tab/\Yl t m 40=Yl s m 40.
Proof.
intros M Base Inputs Site Init Msg Aa Warm Rows.
pose proof(path_mapped _ _ _ _ M Site)as Map.
destruct(YbeT start M Base s tab Site Aa)as(base&Ptr&Space).
destruct(Yd1U start s u m base tab M Base Site Map Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&Gas).
pose proof(YbwF s u tab m base Map Init Aa Ptr Space Warm(YbwJ start s m tab M Base Inputs Site Init Msg Aa))as Array.
destruct Init as(a&ks&ns&ord&A&Low&Rest);unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(YlUE start u t tab m M Base(reached_trans _ _ _ _ _ _ Site(YdH _ _ _ _ _ Warm))Au Low(Yd1E u tab keys nodes order L)Array Rows)as(Af&End&G).
exact(conj Af(conj End(eq_trans G Gas))).
Qed.
End QdjY.
Module QdjZ.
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
Import QG QJ QQ QaX QbH QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaf.
Import ProtectedGlobal.
Import Qa3D Qak Qc7 Qdy Qbe QwS Qzx Qb39.
Definition YlUG:=spine_route YbdJ Yelp.
Example message_to_sender_route:unique_route(binding_tail::YlUG)YbdJ Y0T Y6P/\slot_route(strlit "m")YlUG Yelp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlUH {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Y6P s ->exists m,Ya s(strlit "m")m.
Proof.
intros M Site;destruct message_to_sender_route as(U&Frame).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Site)as(en&Origin&q&u& [= <-] &Edge&Tail).
pose proof(YJ _ _(proj1 M)_ _ Origin)as C.
destruct(Yl0 _ _ _ _ _ _ _ _ en u U C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak en _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YbwK(set_locals ls(dec_clock en))z val C Call)as(m&P& -> &_).
exists m;unfold Ya;lazymatch type of Tail with follows_route _ _ ?st _ _=>rewrite(Ym5 YlUG YbdJ Yelp Y6P(strlit "m")st s(proj2 U)Frame(YfB _ _ _ _ C Edge)Tail);apply YaT end.
Qed.
End QdjZ.
Module Qdja.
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
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QCa QaP Qaaa.
Definition YlUI(p:prog 64):=match p with|Seq(Assign Local _ _) (Seq(While(Cmp Less _(Var Local k))_)_)=>bool_decide(k=strlit "nkeys")|_=>false end.
Lemma YlUJ:unique_route[seq_second;binding_tail]YlUI YbeW Yd1m.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdja.
Module Qdjb.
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
Import QG QJ QQ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc7 QwS Qy5 Q9m Q9n QdjX QdjY QaaL QCa QdjW QdjZ.
Example reached_address_rows_route:unique_route[seq_second;seq_second]YlU5 YSr YbeW.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlUK {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YbwI start ->reached QG.entry_call start YbeW s ->exists aa,Ya s(strlit "aa")aa/\Yd1C s aa.
Proof.
intros M B Arrays Site.
destruct(YeW _ _ _ _ _ _ reached_address_rows_route(proj1 M)Site)as(v&V&Rows).
destruct(YeW _ _ _ _ _ _ YbwE(proj1 M)V)as(w&W&Warm).
destruct(YlUH start w M W)as(m&Msg).
pose proof(YlUD start w m M B W Msg)as Init.
destruct Init as(aa&k&n&o&Aa&Room&Data).
assert(Init:YbdH w m)by(exists aa,k,n,o;auto).
destruct(YlUF start w v s m aa M B Arrays W Init Msg Aa Warm Rows)as(As&Layout&_).
exists aa;auto.
Qed.
End Qdjb.
Module Qdjc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qdj QFb Qh7 Qae QCM.
Import alignment.
Import QfR QnT QaaL QaP QaaJ Qaaf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qdj QFb Qh7 Qae QCM.
Import alignment.
Import QfR QnT QaaL.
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
Import QaR Qe7 QU Qaz QbZ Qap QT QN QdX Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qfb QnJ Qd4 QaK Qau Qkz.
Import Qgm Qa8 Qau QaK QnJ Qkz Qc6 QcM QSF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Lemma YlUL {F}(s:state 64 F)tab cap keys nodes order pos next size lanes half:Y5X s tab keys nodes order size(8*lanes)cap pos next ->YbdA s keys nodes order cap ->2<=cap ->0<w2n next<=cap+1 ->w2n next=2*w2n pos ->cap=2*half ->sourceBase<=w2n tab ->Ylj size ->1<=lanes ->exists hp r,Yq r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybi s hp r.
Proof.
intros(Fresh&root&live&tag& [Route Link] &Before)(Ak&An&Ao&hp&Hp&Grow&Lim)Min Nx Two ->Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yq:=tab;Yau:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YKU;unfold Y0P,table_stride,Yc5;cbn[Yq Yau table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
right;exists pos,next;split;[split;[exact Fresh|exists root,live,tag;auto]|split;[lia|exact Two]].
Qed.
Lemma YlUM {F}(s:state 64 F)tab keys nodes order size lanes half:fresh_layout s tab keys nodes order(n2w 0)size(8*lanes) (2*half) (n2w 1) ->Yep s tab ->YbdA s keys nodes order(2*half) ->1<=half ->sourceBase<=w2n tab ->Ylj size ->1<=lanes ->exists hp r,Yq r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybi s hp r.
Proof.
intros Fresh Empty(Ak&An&Ao&hp&Hp&Grow&Lim)Min Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yq:=tab;Yau:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YKU;unfold Y0P,table_stride,Yc5;cbn[Yq Yau table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
left;split;[exact(proj1 Fresh)|split;[exact(proj2 Fresh)|exact Empty]].
Qed.
Definition ready_table {F}(s:state 64 F)tab:=exists hp r,Yq r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybi s hp r.
Lemma YlUN {F}(s:state 64 F)tab:sourceBase<=w2n tab ->Yd1C s tab ->ready_table s tab.
Proof.
intros Base(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even).
exact(YlUL s tab cap keys nodes order pos next 20 3 half Link Back Min Nx Two Even Base ltac:(unfold Ylj;auto)ltac:(lia)).
Qed.
Lemma YlUO {F}(s:state 64 F)tab:sourceBase<=w2n tab ->storage_table_state s tab ->ready_table s tab.
Proof.
intros Base[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even)].
- exact(YlUM s tab keys nodes order 52 7 8 Fresh Empty Back ltac:(lia)Base ltac:(unfold Ylj;auto)ltac:(lia)).
- exact(YlUL s tab cap keys nodes order pos next 52 7 half Link Back Min Nx Two Even Base ltac:(unfold Ylj;auto)ltac:(lia)).
Qed.
Lemma ready_heap {F}(s:state 64 F)tab:ready_table s tab ->has_heap s.
Proof. intros(hp&r&_&Hp&Lim&_);exists 0,hp;split;[exact Hp|lia]. Qed.
Lemma YlUP {F}(s:state 64 F)tab:sourceBase<=w2n tab ->ready_table s tab ->room s<=251658241.
Proof.
intros Base(hp&r&_&Hp&Lim&Le&_);rewrite(Yvq s hp Hp Lim);unfold sourceBase in Base;change(w2n Yy)with 2952790016 in*;lia.
Qed.
  Definition insertion(name:varname)(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;e;Const(n2w 1)].
Lemma insertion_alive {F}(s:state 64 F)name e tab:mapped s ->Ya s name tab ->ready_table s tab ->YcD 12 s(insertion name e) (YE(insertion name e)+(Ynk+0)).
Proof.
intros M Aa(hp&r&Addr&Hp&Lim&_&Ready).
apply alive_call;[exact M| |reflexivity|intros;discriminate|intros;discriminate].
intros body ls rt(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Local name;e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Aa;rewrite Aa in Args.
destruct(eval s e)as[v|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch goal with|- YcD _ ?x _ _=>set(en:=x)end.
refine(YkcP 12 en hp r(panSem.Word(n2w 1))ltac:(lia)_(ex_intro _ 0(ex_intro _ hp(conj Hp(conj(N.le_0_l _)Lim))))eq_refl).
split;[exact M|split;[unfold Ya;rewrite Addr;reflexivity|split;[exact Hp|split;[exact Lim|exact(QVU.YyS s en hp r eq_refl Ready)]]]].
Qed.
  Theorem YlUQ {F} C g b(I:state 64 F ->N ->Prop)row fail: (forall s n v r u k,I s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YE b(dec_clock s)=Some k ->match r with None|Some panSem.Continue=>k+C*room u<=row+C*room s/\exists m,m<n/\I u m|_=>k<=fail end) ->forall n s r t,I s n ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YE(While g b)s=Some k ->k<=YE(While g b)+(YE(While g b)+row)*n+fail+C*room s.
Proof.
intro Step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t J E Good k W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:Ck;[injection W as<-;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(Nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE b(dec_clock s))as[j Jw].
pose proof(Step _ _ _ _ _ _ J G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)Ck B Nt Jw)as Next.
rewrite<-YaR,Jw in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[injection W as<-;nia].
all:destruct Next as(Paid&m&Less&Inv);destruct(YaB YE(While g b)u)as[h H];pose proof(IH _ Less u _ _ Inv E Good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdjc.
Module Qdjd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import QdO QfR Qy5 Q6A QCa Q7q Qj8 Q89 Q8Z Qac QaaQ QaaL QaaS Q9m Q9n QaP Qaaa Qaab Qaae Qaaf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import QdO QfR Qy5 Q6A QCa Q7q Qj8 Q89 Q8Z Qac QaaQ QaaL QaaS Q9m Q9n QaP Qaag Qaaa Qaaf Qaab QdjW Qb2c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import QdO QfR Qy5 Q6A QCa Q7q Qj8 Q89 Q8Z Qac QaaQ QaaL QaaS Q9m Q9n.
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
Import QG QJ QQ QaX QbH QU QN QT Qac Qfj Qaw Qaf.
Import Qae ProtectedGlobal.
Import Qa3D Qc7 Q3b Qbe QaZ Q8Z Qy5 Q6A Qj8 Q9m Q9n QdjX Q89 QaaL QCa QdjW QdjZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import QdO QfR Qy5 Q6A QCa Q7q Qj8 Q89 Q8Z Q9m Qac Q9n QaP QaZ QU.
Import asm.
Import Q3b Qb2c.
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
Import Qpk Qau Qa8 QaP QaM QJ Qab QQ Qac Qxb Qiz Qaf.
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
Import Qtu Qms QzX Qaw Qpk QL1 QaW QSO QuD.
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
Import QG QN QQ QaM QcO QJ Qab Qpk Qaw Qac Qtu Q7K QIg QCd QuD QuC Qfa.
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
Import Qbs QaP QdB QQ QG QN QJ Qaf Qae QaT Qau Qas Qab QU Qac ProtectedGlobal Qaw QT QaM QEm QHm Qiz SiteTracker QbL Qb2j QqP QcF5 Qxb QlD Qb2c Qb2t Qpk QbY QcGN QcGP QcGO QQA QyC QSN QcHf Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 QbP QbH Qhf Qfw QWD QiP Qbe Qr0 Qaz Qap QaR.
Import QcGH QaX Q4l Q3b QVe Qb11 QcK QcL Qdk QuH Qfj QaO QdOf QdOg QdOi QaW Qll QdOj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import QdO QfR Qy5 Q6A QCa Q7q Qj8 Q89 Q8Z Qac QaaQ QaaL QaaS Q9m Q9n QaP Qaaa Qaab Qaae Qaaf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhS QaW QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import QdO QfR Qy5 Q6A QCa Q7q Qj8 Q89 Q8Z Qac QaaQ QaaL QaaS Q9m Q9n.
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
Import QaR Qe7 QU Qaz QbZ Qap QT QN QaO Qbf QdX Qfb Qpu QJB QHI Qik QJh Qbt QQ Qga Qc6 QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qfb QnJ Qau Qkz.
Import Qbt Qa8 Qau QnJ Qkz Qc6 QcM QSF Qdja Qdjb QaaQ Qaaf Qaag Qaab QCa Qbf Qap QdOg QbXh QcGH QdjS Qdjc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Example loops_same:QdOj.warm_loop=access_loop/\QdOj.Ykqt=storage_loop/\QdOj.Y92 QdOj.warm_mark QdOj.warm_loop=YSr/\QdOj.Y92 QdOj.Ykqo QdOj.Ykqt=Yd1m.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example bodies_same:YbeV=Seq(insertion(strlit "aa")access_key)YbdN/\Yd1p=Seq(insertion(strlit "ak")Yve)YbdN.
Proof. vm_compute;split;reflexivity. Qed.
Definition round_fee:N:=60800.
Example keys_small:YE(insertion(strlit "aa")access_key)<=60/\YE(insertion(strlit "ak")Yve)<=60.
Proof. vm_compute;split;discriminate. Qed.
Lemma YlUR {F}:@Yb7 F YE YbdN 20.
Proof.
assert(Q:exists n,Ydp(fun _=>None)YbdN=Some n/\n<=20)by(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]).
destruct Q as(n&Q&Le);intros z r t k Mz E Nt W.
pose proof(Yeg(fun _=>None)ltac:(intros f ps p sh m _ X;discriminate X)YbdN n Q z r t k Mz E Nt W);lia.
Qed.
Lemma YlUS {F}(s:state 64 F)name e tab:YE(insertion name e)<=60 ->mapped s ->Ya s name tab ->ready_table s tab ->YcD 12 s(Seq(insertion name e)YbdN)round_fee.
Proof.
intros Small M Aa Ready.
refine(Yjx 12 s _ _ _(YjP 12 s _ _ _ 20(insertion_alive s name e tab M Aa Ready)_)_).
- intros u E Hu;pose proof(YI _ _ _ _ E M)as Mu;exact(Ysv 12 u YbdN 20 eq_refl Mu Hu(fun r t k=>YlUR u r t k Mu)).
- unfold round_fee,Ynk;lia.
Qed.
Lemma below_count {F}(s:state 64 F)e j(n w:word 64):Ya s YvL(n2w j) ->eval s e=Some(ValWord n) ->j<=w2n n ->eval s(Cmp Less(Var Local YvL)e)=Some(ValWord w) ->w<>n2w 0 ->j<w2n n.
Proof.
intros I N0 J G Nz;destruct(N.eq_dec j(w2n n))as[->|Ne];[|lia];exfalso.
rewrite n2w_w2n in I;cbn[eval]in G;unfold Ya in I;rewrite I,N0 in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;contradiction.
Qed.
  Theorem YlUT {F} m i g b rest(start u s:state 64 F)q:Ykql m i(While g b)rest ->panSem.code start=Yi ->reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x/\ evaluate(Assign Local i(panLang.Const(n2w 0)),x)=(None,s).
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(Ykqm m u s q _ D(YJ _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(YkT _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst;pose proof Run as Keep.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists x;split;[exact Rx|split;[reflexivity|exact Keep]].
Qed.
Lemma YlUU {F}(s:state 64 F)k(a b:word 64):Ya s k a ->Ya s k b ->a=b.
Proof. unfold Ya;intros A B;rewrite A in B;exact(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>a end)B). Qed.
Section Warm.
Context(start:state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Definition YlUV(s:St)(n:N):=exists(v:St)tab array c j,reached QG.entry_call start YSr v/\Ya v(strlit "aa")tab/\ reached YSr v access_loop s/\mapped s/\Ya s(strlit "aa")tab/\Yd1C s tab/\Ya s(strlit "al_addrs")array/\ Ya s(strlit "nal")c/\Ya s YvL(n2w j) /\j<=w2n(c+n2w 1)%w/\YPq s tab array(w2n(c+n2w 1)%w) /\n=w2n(c+n2w 1)%w-j.
Lemma YlUW(v:St)tab:reached QG.entry_call start YSr v ->Ya v(strlit "aa")tab ->Ybvz YSr v tab.
Proof.
intros At Aa t Site;destruct(Ybee start v tab M Base At Aa t Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(Ybw3 start v t hp M Base At Site Hp)))).
Qed.
Lemma YlUX(s u:St)n w:YlUV s n ->eval s YbeU=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(YbeV,dec_clock s)=(None,u) ->exists m,m<n/\YlUV u m.
Proof.
intros(v&tab&array&c&j&At&Av&Path&Ms&Aa&Layout&A&Nl&I&J&Bound& ->)G Nz Tick Iter.
assert(Lt:j<w2n(c+n2w 1)%w)by exact(below_count s _ j _ w I(Ybg s _ _ _ Nl)J G Nz).
pose proof(Ybw4 start v tab M Base At Av)as Low.
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Body.
assert(Room:w2n(n2w 0:word 64)+176<=w2n tab)by(unfold sourceBase in Low;change(w2n(n2w 0:word 64))with 0;lia).
destruct(Yd1P YSr v(dec_clock s)u tab(n2w 0)array _ j(YlUW v tab At Av)Low Body Ms Aa Room Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&_).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
exists(w2n(c+n2w 1)%w-(j+1));split;[lia|].
exists v,tab,array,c,(j+1);split;[exact At|split;[exact Av|split;[exact Next|split;[exact(YI _ _ _ _ Iter Ms)|split;[exact Au|split;[exact Lu|]]]]]].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "al_addrs")YbeV eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "nal")YbeV eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact Iu|split;[lia|split;[exact Bu|reflexivity]]].
Qed.
Hypothesis Arrays:YbwI start.
Hypothesis Counts:QdjS.row_counts start.
Lemma YlUY(x:St):reached QG.entry_call start YSr x ->evaluate(Assign Local(strlit "i")(panLang.Const(n2w 0)),x)=(None,set_var(strlit "i")(ValWord(n2w 0))x) ->exists n,n<=QdjS.address_limit+1/\YlUV(set_var(strlit "i")(ValWord(n2w 0))x)n.
Proof.
intros V Reset.
destruct(QdjS.warm_count start Counts x ltac:(rewrite(proj1(proj2(proj2 loops_same)));exact V))as(c&Nl&Le).
destruct(YeW _ _ _ _ _ _ YbwE(proj1 M)V)as(w&W&Warm).
pose proof(path_mapped _ _ _ _ M W)as Mw;pose proof(path_mapped _ _ _ _ M V)as Mx.
destruct(YlUH start w M W)as(m&Msg).
pose proof(YlUD start w m M Base W Msg)as Init.
pose proof Init as(tab&k0&n0&o0&Aa&Low&_).
destruct(YbeT start M Base w tab W Aa)as(base&Ptr&Space).
destruct(Yd1U start w x m base tab M Base W Mw Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&_).
pose proof(YbwF w x tab m base Mw Init Aa Ptr Space Warm(YbwJ start w m tab M Base Arrays W Init Msg Aa))as(array&c' &A&Nl' &Bound).
assert(c'=n2w c)by(unfold Ya in Nl,Nl';rewrite Nl in Nl';injection Nl' as<-;reflexivity);subst c'.
set(s:=set_var(strlit "i")(ValWord(n2w 0))x).
assert(Cnt:w2n(n2w c+n2w 1:word 64)%w<=QdjS.address_limit+1).
{ rewrite word_add_n2w,w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|lia]. }
exists(w2n(n2w c+n2w 1:word 64)%w-0);split;[lia|].
exists x,tab,array,(n2w c),0;split;[exact V|split;[exact Au|split]].
- pose proof(proj1 access_commands)as Shape;rewrite Shape.
eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run _ _ x s)]|apply seq_left_run].
exact Reset.
- split;[exact Mx|split;[unfold s;apply Yat;[discriminate|exact Au]|split;[exact(Yd1E x tab keys nodes order L)|]]].
split;[unfold s;apply Yat;[discriminate|exact A]|split;[unfold s;apply Yat;[discriminate|exact Nl]|split;[apply YaT|split;[lia|split;[exact Bound|reflexivity]]]]].
Qed.
Lemma YlUZ(s:St):reached QG.entry_call start access_loop s ->exists n,n<=QdjS.address_limit+1/\YlUV s n.
Proof.
refine(YkqF QG.entry_call start YbeU YbeV(fun s=>exists n,n<=QdjS.address_limit+1/\YlUV s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(YlUT _ _ _ _ _ start u x q Ykqu(proj1 M)R E No ltac:(vm_compute;discriminate))as(y&Ry& -> &Reset).
change(reached QG.entry_call start(QdOj.Y92 QdOj.warm_mark QdOj.warm_loop)y)in Ry.
rewrite(proj1(proj2(proj2 loops_same)))in Ry;exact(YlUY y Ry Reset).
- intros x w t r _(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfF _(proj2(proj2 access_commands))_ _ _ Run)]);subst r.
destruct(YlUX x t n w I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
  Definition YlUa:=YE access_loop+(YE access_loop+round_fee)*(QdjS.address_limit+1)+12*251658241.
Theorem YlUb fail:YbY QG.entry_call start YbeV fail ->YbY QG.entry_call start access_loop(YlUa+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(YlUZ s R)as(n&Le&I).
set(inv:=fun x m=>YlUV x m/\reached QG.entry_call start access_loop x).
assert(Bound:k<=YE access_loop+(YE access_loop+round_fee)*n+fail+12*room s).
{ refine(YlUQ 12 YbeU YbeV inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(v&tab&array&c&j&At&Av&Path&Mx&Aa&Layout&_).
pose proof(Ybw4 start v tab M Base At Av)as Low.
pose proof(YfF _(proj2(proj2 access_commands))_ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YcD 12(dec_clock x)YbeV round_fee).
{ rewrite(proj1 bodies_same);exact(YlUS(dec_clock x) (strlit "aa")access_key tab(proj1 keys_small)Mx Aa(YlUN(dec_clock x)tab Low Layout)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(YlUX x u m w Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(v&tab&array&c&j&At&Av&_&_&_&Layout&_).
pose proof(Ybw4 start v tab M Base At Av)as Low.
pose proof(YlUP s tab Low(YlUN s tab Low Layout))as Rs.
unfold YlUa;nia.
Qed.
  Hypothesis Keys:YekT start.
Definition slot_state(s:St)(n:N):=exists tab array c j,sourceBase<=w2n tab/\(0<w2n c ->w2n array+52*w2n c+7<=w2n tab) /\mapped s/\Ya s(strlit "ak")tab/\storage_table_state s tab/\ Ya s(strlit "al_keys")array/\Ya s(strlit "nkeys")c/\Ya s YvL(n2w j) /\j<=w2n c/\n=w2n c-j.
Lemma YlUc:ordinary_with_bytes Yd1p=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_next(s u:St)n w:reached QG.entry_call start storage_loop s ->slot_state s n ->eval s storage_guard=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Yd1p,dec_clock s)=(None,u) ->exists m,m<n/\slot_state u m.
Proof.
intros Site(tab&array&c&j&Low&Bound&Ms&Ak&Table&A&Nl&I&J& ->)G Nz Tick Iter.
assert(Lt:j<w2n c)by exact(below_count s(Var Local(strlit "nkeys"))j c w I Nl J G Nz).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd1x start(dec_clock s)u tab array(w2n c)j M Base At Ms Ak Low Table A I Lt(Bound ltac:(lia))Iter)as(AkU&IU&Layout&_).
exists(w2n c-(j+1));split;[lia|].
exists tab,array,c,(j+1);split;[exact Low|split;[exact Bound|split;[exact(YI _ _ _ _ Iter Ms)|split;[exact AkU|split;[right;exact Layout|]]]]].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "al_keys")Yd1p eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "nkeys")Yd1p eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact IU|split;[lia|reflexivity]].
Qed.
Lemma YlUd(u:St):reached QG.entry_call start Yd1m u ->exists n,n<=QdjS.slot_room/\slot_state(set_var(strlit "i")(ValWord(n2w 0))u)n.
Proof.
intros U.
destruct(QdjS.slots_count start Counts u ltac:(rewrite(proj2(proj2(proj2 loops_same)));exact U))as(c&Nl&Le).
destruct(YeW _ _ _ _ _ _ YlUJ(proj1 M)U)as(s&Site&Construct).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ M U)as Mu;pose proof(proj1 Ms)as C.
destruct(YlUK start s M Base Arrays Site)as(aa&Aa&Table).
destruct(YeW _ _ _ _ _ _ YlU9(proj1 M)Site)as(fields&At&Prefix).
destruct(YekU start fields M Base Keys At)as(keys&k&stop&Key&Nk&Limit&Hp&Room).
assert(Cast:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
destruct(YlUB fields s keys(n2w k)stop(path_mapped _ _ _ _ M At)Hp ltac:(rewrite Cast;exact Room)Key Nk Prefix)as(Ks&Ns&storage&H&Bound).
destruct(Yd1v start s YbeW M Base eq_refl Site)as(tab&Ht&Low&Top&Al).
assert(tab=storage)by(unfold Yn in H;rewrite Ht in H;injection H as<-;reflexivity);subst tab.
destruct(Yd1o s u aa storage Ms Ht Low Top Al Table Aa Construct)as(_&Ak&an&ao&ac&sk&sn&so&Fresh&Empty&Back&_).
assert(Ku:Ya u(strlit "al_keys")keys)by(unfold Ya;rewrite(Ym5 _ _ _ _(strlit "al_keys")s u YlUJ eq_refl C Construct);exact Ks).
assert(Nu:Ya u(strlit "nkeys")(n2w k))by(unfold Ya;rewrite(Ym5 _ _ _ _(strlit "nkeys")s u YlUJ eq_refl C Construct);exact Ns).
assert(Eq:(n2w k:word 64)=n2w c)by exact(YlUU u _ _ _ Nu Nl).
exists(w2n(n2w k:word 64)-0);split;[rewrite Eq,w2n_n2w,N.sub_0_r;eapply N.le_trans;[apply N.Div0.mod_le|exact Le]|].
exists storage,keys,(n2w k),0;split;[exact Low|split;[intros _;lia|split;[exact Mu|split;[apply Yat;[discriminate|exact Ak]|split;[left;exists sk,sn,so;exact(conj Fresh(conj Empty Back))|]]]]].
split;[apply Yat;[discriminate|exact Ku]|split;[apply Yat;[discriminate|exact Nu]|split;[apply YaT|split;[lia|reflexivity]]]].
Qed.
Lemma YlUe(s:St):reached QG.entry_call start storage_loop s ->exists n,n<=QdjS.slot_room/\slot_state s n.
Proof.
refine(YkqF QG.entry_call start storage_guard Yd1p(fun s=>exists n,n<=QdjS.slot_room/\slot_state s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(QdjS.slots_entry start M q u x R E No)as(_&y&Ry& ->).
rewrite(proj2(proj2(proj2 loops_same)))in Ry;exact(YlUd y Ry).
- intros x w t r Rx(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfF _ YlUc _ _ _ Run)]);subst r.
destruct(slot_next x t n w Rx I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
Definition YlUf:=YE storage_loop+(YE storage_loop+round_fee)*QdjS.slot_room+12*251658241.
Theorem YlUg fail:YbY QG.entry_call start Yd1p fail ->YbY QG.entry_call start storage_loop(YlUf+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(YlUe s R)as(n&Le&I).
set(inv:=fun x m=>slot_state x m/\reached QG.entry_call start storage_loop x).
assert(Bound:k<=YE storage_loop+(YE storage_loop+round_fee)*n+fail+12*room s).
{ refine(YlUQ 12 storage_guard Yd1p inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(tab&array&c&j&Low&_&Mx&Ak&Table&_).
pose proof(YfF _ YlUc _ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YcD 12(dec_clock x)Yd1p round_fee).
{ rewrite(proj2 bodies_same);exact(YlUS(dec_clock x) (strlit "ak")Yve tab(proj2 keys_small)Mx Ak(YlUO(dec_clock x)tab Low Table)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(slot_next x u m w Rx Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(tab&array&c&j&Low&_&_&_&Table&_).
pose proof(YlUP s tab Low(YlUO s tab Low Table))as Rs.
unfold YlUf;nia.
Qed.
End Warm.
  Theorem YlUh:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in YbwI start/\YekT start).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YkqC))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yac _ _ _ D)as B.
cbv zeta;set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yoi u ->Yn u array ->Yhmw u array).
{ intros u array Ru Hp;apply(YkqD 2 start u array);refine(Rows0(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
apply(YgOj start M B).
- intros u array Ru Hp;destruct(Rows u array Ru Hp)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
exists n,be,key;repeat(split;[assumption|]);intro Pos;destruct(Data Pos)as(tx&records&Tx&In&_);exists tx,records;auto.
- intros u tx n Ru Tx Nal Pos Small.
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&_).
destruct(Rows u array Ru H)as(n' &be&key&Nal' &Small' &_&_&_&_&Data).
assert(n'=n)by(pose proof(f_equal w2n(YlUU u _ _ _ Nal' Nal))as Eq;change(dimword 64)with 18446744073709551616 in*;rewrite !w2n_n2w,!N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);exact Eq);subst n'.
destruct(Data Pos)as(tx' &records&Tx' &_&Field&Wide).
assert(tx'=tx)by(unfold Ya in Tx,Tx';rewrite Tx in Tx';injection Tx' as<-;reflexivity);subst tx'.
exact(conj Wide Field).
Qed.
Definition YlUi:N:=Eval vm_compute in YlUa.
Definition YlUj:N:=Eval vm_compute in YlUf.
Example totals:YlUa=YlUi/\YlUf=YlUj.
Proof. vm_compute;split;reflexivity. Qed.
Example rows_same:QdOj.warm_body=YbeV/\QdOj.Ykqs=Yd1p.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YlUk:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall row, (YbY QG.entry_call start QdOj.warm_body row ->YbY QG.entry_call start QdOj.warm_loop(YlUi+row)) /\ (YbY QG.entry_call start QdOj.Ykqs row ->YbY QG.entry_call start QdOj.Ykqt(YlUj+row))).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ QdjS.covered_row_counts YlUh)))).
intros input ctxt s0 k(D&Facts&Counts&Arrays&Keys);cbv zeta in*.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yac _ _ _ D)as B.
intro row;rewrite(proj1 rows_same),(proj2 rows_same),(proj1 loops_same),(proj1(proj2 loops_same)),<-(proj1 totals),<-(proj2 totals).
split;intro Row;[exact(YlUb _ M B Arrays Counts row Row)|exact(YlUg _ M B Arrays Counts Keys row Row)].
Qed.
End Qdjd.
Module Qdje.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgi QSl QQV QvY QaP Qae Qad QQ Qaa QaN QaI QZ QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YlUl {F}(s:state 64 F)l(P:footprint)n cap:=exists hp data,Yn s hp/\Yfa s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\ w2n data+8*cap<=w2n hp<=w2n Yy/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\ (w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem YlUm {F}(s z t:state 64 F)l P n cap key e rv value:mapped s ->YlUl s l P n cap ->evaluate(Yh guestFn_lst_push,YML s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YlUl t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcNG s l P).
{ apply(YdUR s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye8v(YML s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdUS s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbQ writer t(Var Local key)e _ value(YaT _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yab hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yo by(pose proof(w2n_lt(if n<?cap then hp else Yab hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yab hp(n2w(8*cap*2))),base;split.
+unfold Yn;rewrite(proj2(Ybm _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold Yfa,Yl in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yo in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End Qdje.
Module Qdjf.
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
Import QN QT QU QZ Qa1 Qnc Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qaz Qap QbZ.
Local Opaque source_work.
Theorem YlUn {F}(s t:state 64 F)l data n cap esz rv:Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word n ->Yl s l 16=panSem.Word cap ->w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->forall k,source_work YE(Yh guestFn_lst_push)s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite YaR in W.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YtB s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YtB one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold Yh,guestFn_lst_push in W;cbn[work_layer panLang.body]in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn[evaluate_body eval]in W;rewrite Ne,Ce in W;cbn[ValWord word_cmp]in W;rewrite Low in W.
rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
rewrite Ne in W;cbn[ValWord]in W;rewrite Low in W;cbn[negb ValWord]in W.
repeat rewrite(proj2(bool_decide_spec _)eq_refl)in W.
cbn[negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as<-;vm_compute;discriminate.
Qed.
End Qdjf.
Module Qdjg.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QSc QeL QJ SiteTracker QG QQ QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaP QbY Qc7 Qgn QaM Qab QXc.
Import QSH QvY.
Import QaL QcR QaB Qtj QaZ Qdb QQz Qdje Qdjf Qaz Qap QbZ.
Local Opaque source_work.
Lemma YlUo {F}(s t:state 64 F)bo l(P:footprint)n cap k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YlUl s l P n cap ->evaluate(YwE,s)=(None,t) ->source_work YE YwE s=Some k ->n<cap ->k<=1200.
Proof.
intros M Bo(Dom&Ptr)Live Run W Small.
pose proof(YH1 _ _ _ _ _ _ _ Run)as Tick.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y2r false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YH1 _ _ _ _ _ _ _ Run)]]. }
destruct(Ya2 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yuq _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdTq false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMY s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YS3 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite YaR in W;unfold YwE in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp&data&H& (B&Len&K) &Pos&Size&Head& (End&Lim) &_).
assert(Fit:cap<dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(YaB YE(Yh guestFn_lst_push)(YML s l))as(j&J).
pose proof(YlUn(YML s l)z l data(n2w n)(n2w cap)(n2w 8)rv eq_refl eq_refl B Len K ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia)Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold YiK,YnW,QbR.Yyj in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(YaB YE p st)as[h A];rewrite A in W;rewrite YaR in A;cbn[work_layer]in A;lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold YiK,YnW,QbR.Yyj in A;cbn[option_map]in A;apply same in A;rewrite<-A in W;unfold YiK,YnW,QbR.Yyj in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End Qdjg.
Module Qdjh.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaP QbY Qc7 Qgn QaM Qab QXc.
Import QSH.
Import QaL QcR QaB Qtj QaZ Qdb QbB QQz Qdje.
Theorem YlUp {F}(s t:state 64 F)bo l(P:footprint)n cap:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YlUl s l P n cap ->evaluate(YwE,s)=(None,t) ->YlUl t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y2r false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YH1 _ _ _ _ _ _ _ Run)]]. }
destruct(Ya2 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yuq _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdTq false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMY s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YS3 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YlUm s z mid l P n cap(YJl false)(Y8L false)rv w M Live Call Val Store)as After.
destruct(YcZ _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End Qdjh.
Module Qdji.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsA QcJT QdJN QdOh QxM QdjV QQz Qbf.
Definition YlUq:N:=Eval vm_compute in match Ydp YkaW YwE with Some k=>k|None=>0 end.
Print YlUq.
Lemma YlUr F:@Yb7 F YE YwE YlUq.
Proof. exact(Yeg _(sharp_sound F)YwE YlUq ltac:(vm_compute;reflexivity)). Qed.
End Qdji.
Module Qdjj.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QQ QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ QgF Qag QaP QbY Qc7 Qgn QaM Qab QXc.
Import QaL QQz QMl Qdje Qaz Qap QbZ.
Local Opaque source_work.
Import Qdjg Qdjh Qdji QdKJ QkH.
Definition YlUs n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition YlUt:N:=250000000000000.
Lemma vector_cap {F}(s:state 64 F)l P n c:YlUl s l P n c ->0<c/\n<=c/\c<400000000/\N.log2 c<64.
Proof.
intros(h&data&_&_&Pos&Size&_&End&_).
change(w2n Yy)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem YlUu {F}(s t:state 64 F)bo l(P:footprint)r k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDf s l P ->evaluate(YtC,s)=(r,t) ->r<>Some TimeOut ->source_work YE YtC s=Some k ->k<=YlUt.
Proof.
intros M Bo Cell Slot(hp&data&n&c&V)Run NT W.
set(I:=fun(u:state 64 F)(v:N)=>exists i d,mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 l/\YlUl u l P i d/\v=YlUs i d).
assert(Init:I s(YlUs n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold YtC in Run,W.
enough(B:k<=4+YlUq+YlUs n c)by(unfold YlUt,YlUq,YlUs in*;lia).
refine(Ykcp YE _ YwE I YlUq _(YlUs n c)s r t Init Run NT k W).
intros x m v out z(i&d&Mx&Bx&S&Live& ->)G NZ Tick E Good j J.
pose proof(YlUr F(dec_clock x)_ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(YE5 YwE eq_refl _ _ E)|].
destruct(YlUp(dec_clock x)z bo l P i d Mx Bx S Live E)as(New&Kept).
exists(YlUs(i+1) (if i<?d then d else 2*d)).
assert(Next:I z(YlUs(i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(YI _ _ _ _ E Mx)|split].
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")Yn6 YwE=true)_ _ E);exact Bx.
- split;[split|split].
+rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+unfold Yl;rewrite Kept by exact Cell;exact(proj2 S).
+exact New.
+reflexivity. }
change(YE(While(panLang.Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "nl")))YwE))with 4.
destruct(vector_cap _ _ _ _ _ Live)as(Pos&Le&Top&Bits).
split;[|split;[exact Next|]].
all:unfold YlUs,YlUq in*;destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(YlUo(dec_clock x)z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End Qdjj.
Module Qdjk.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qxb Qiz Qaf.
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
Import Qtu Qms QzX QL1 QaW QSO QuD.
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
Import QG QQ QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QG QJ Qaf QaT Qau Qas Qab QU ProtectedGlobal QT QaM QEm Qc9 QHm Qiz SiteTracker QbL QqP Qxb QlD Qb2t QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 QbP Qhf Qfw QWD QiP Qbe Qr0 QaR.
Import QaX Q4l QbXp Q3b Q3m QVe Qb11 QU6 Q17 QdOf QdOg QdOi QaW QcC Qll QdOj.
Open Scope N_scope.
Import QdjS Q7V Q3m QdPQ.
Definition YlUv(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") &&bool_decide(n=strlit "nal")|_=>false end.
Definition YlUw:=Seq YVG YvN.
Definition YlUx:=Dec(strlit "i")One(panLang.Const(n2w 0))YlUw.
Lemma YlUy: (forallb(Yrn YlUv Ymt)(functions guestAst)=true/\YeM(Yjw YlUv)QG.entry_call=[YlUw;YVG]) /\ YqC(heads YlUv)YlUx/\YlUv YVG=true/\YeM YlUv QG.entry_call=[YVG].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlUz:Ykqg(heads YlUv)YlUw YEn Yoi/\ spine_slot(heads YlUv) (strlit "nal")YZh=true/\heads YlUv Yoi=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma YlV0 q u s:reached QG.entry_call start q u ->child_run q u YVG s ->q<>YVG ->Ya s(strlit "i") (n2w 0) /\exists n,Ya s(strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct YlUy as((D&Only) &Par&Hit&_).
pose proof(Ykqm YlUv u s q _ D(YJ _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YlUw in Edge;inversion Edge;subst;reflexivity).
destruct YlUz as(A&B&C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(YkT _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
unfold YlUx in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;apply YaT.
Qed.
Theorem YlV1 row:YbY QG.entry_call start YJI row ->YbY QG.entry_call start YVG(scan_cost(below(strlit "i")Ykqq)YJI row address_limit).
Proof.
change YVG with(While(below(strlit "i")Ykqq)YJI).
apply YkqG;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nal")YJI st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YlV0 q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End Qdjk.
Module Qdjl.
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
Import QN QT QU QQ QaP QaI Qaa Qh5 Qeg Qbe QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qhl Qam Qdb QaZ QbB QfA QUo Qbt Qap Qbf.
Definition dst:=YdJo(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):evaluate(YdJp,s)=(None,t) ->exists data i,Ya s(strlit "stable_lp")data/\ Ya s(strlit "i")(n2w i).
Proof.
unfold YdJp;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(YdJo(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold YdJo in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import QkH QaW QG.
Definition remaining {F}(s:state 64 F):N:=match eval s dst with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(YdJr,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(Ya2 _ _ _ _ Run)as(u&Put&Step).
destruct(destination _ _ Put)as(data&i&D&I).
destruct(Yuq _ _ _ _ Put)as(v&V);destruct(Yg4 _ _ _ V)as[w ->].
destruct(YbQ _ _ _ _ _ _(YdJu s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YCD in Domain as(_&Limit).
destruct(YcZ _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybm _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybg _ _ _ _ Iu)in A;injection A as<-.
unfold remaining,dst;rewrite(YdJu s _ data i D I).
erewrite(YdJu _ _ data(i+1)).
- replace((i+1)*8)with(i*8+8)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn[ValWord]. rewrite Yo by(change(dimword 64)with 18446744073709551616;lia). lia.
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D].
- rewrite<-word_add_n2w;apply YaT.
Qed.
Definition row_fee:=Eval vm_compute in match Ydp(fun _=>None)YdJr with Some n=>n|None=>0 end.
Lemma YlV2 {F}:@Yb7 F YE YdJr row_fee.
Proof. apply(Yeg(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YlV3:N:=YE YdJs+(YE YdJs+row_fee)*33806089705.
Lemma YlV4 {F}:@Yb7 F YE YdJs YlV3.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold YdJs in Run,W.
refine(N.le_trans _ _ _(Yn7 YE _ YdJr(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(YlV2(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YE5 YdJr eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YI _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition YlV5(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(Store _ _)_)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:YeM YlV5 QG.entry_call=[YdJs].
Proof. vm_compute;reflexivity. Qed.
Print YlV3.
End Qdjl.
Module Qdjm.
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
Import Qtu Qms QzX QL1 QaW QSO QuD.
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
Import QG QQ QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QG QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD Qb2t QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP Qr0 Qap QaR.
Import QaX Q4l Q3m QVe Qb11 QaW Qll QdOf QdOj QdOk QdOi QdOn QG8 Q7c QcM QdOm QdPD QkI Qgf QbY Qbf QdPQ QdjS QdjV.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykqq)YZX copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in Qdjd.YlUi+warm_row.
Definition slots_price:N:=Eval vm_compute in Qdjd.YlUj+Yktv.
Print warm_price.
Print slots_price.
Import Qdjj QQz Qbt Qap QJ Qdjk Q3m.
Definition YlV6:=Eval vm_compute in match Ydp(fun _=>None)YJI with Some n=>n|None=>0 end.
Lemma YlV7:Ydp(fun _=>None)YJI=Some YlV6.
Proof. vm_compute;reflexivity. Qed.
Lemma YlV8 {F}:@Yb7 F YE YJI YlV6.
Proof. apply(Yeg(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact YlV7]. Qed.
Definition YlV9:=Eval vm_compute in scan_cost(below(strlit "i")Ykqq)YJI YlV6 address_limit.
Import Qdjl.
Definition tx_loops:=[(YlV5,YlV3);(YlUv,YlV9);(copy_mark,QdjT.YlTx);(inner_mark,Ykqb);(Ykr4,Yktw);(warm_mark,warm_price);(Ykqo,slots_price);(log_mark,YlUt);(Ykr6,Yktx)].
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yi3 YrP message_rows row_table row_price YIC YeM tx_loops copy_price warm_price slots_price Yktw Yktx.
Theorem tx_loops_ok(Warm:forall row, (YbY QG.entry_call start QdOj.warm_body row ->YbY QG.entry_call start QdOj.warm_loop(Qdjd.YlUi+row)) /\ (YbY QG.entry_call start QdOj.Ykqs row ->YbY QG.entry_call start QdOj.Ykqt(Qdjd.YlUj+row))):row_counts start ->YkrE start Yktr ->List.Forall(Ya0 QG.entry_call start)YrP ->YbY QG.entry_call start YtC YlUt ->Yksc QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(YAO QG.entry_call start YrP G)as E.
destruct Yku3 as(R1&R2&R3&R4&R5);destruct Yku4 as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:Yksc QG.entry_call start Yktu).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(YkuE start _ _ _(proj1 M)S1(Ydy _ _ _ _(Ykqe _))). }
assert(Empty:Yksc QG.entry_call start[])by apply List.Forall_nil.
pose proof(YS7 QG.entry_call start Yktu _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)stable_origin(Ydy _ _ _ _ YlV4))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M) (proj2(proj2(proj2 YlUy))) (YlV1 start M Counts _(Ydy _ _ _ _ YlV8)))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S3(QdjU.YlU2 start M Counts))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S1(Ydy _ _ _ _(Ykqe _)))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S6(YkrD start M _ B4))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S4(proj1(Warm warm_row)B2))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S5(proj2(Warm Yktv)B3))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(YkuE start _ _ _(proj1 M)S7(YkrF start M Yktr _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End Qdjm.
Module Qdjn.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qaz QgF Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 QaL Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 QYF Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK Qagi ProtectedGlobal Qcrr QZ Qag Qan QbM Qac QbX Qat Qae Q5D QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qab Q0s QbH Qbp QOS Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL Qkp QcrX Q5h QcrY Qd0b.
Import QN QT QG QQ QJ Qai QaM Qav Qa5 QkD QE2 Q6D Qcqj.
Import Basic HostMemory.
Import Qgf IRBackCapBuilderShift.
Import QdOo QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QcrV Qau.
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
Import QZ QT Qag Qan QQ QbM Qac Qai QJ QbX QnN QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qab Q0s Qav QbH Qbp QOS.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QQz QcmL QaM Qkp.
Import Q15 Qcqt Qcqy QcrX QWQ Qau.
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
Import QZ QT Qag Qan QQ QbM Qac Qai QJ QbX QnN QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Q0s Qv8 QaP Qbp QaL.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qab Qav QOS QQz QTb QWQ QY1 QeL QaM Qkp Q0z QMl QcmQ Qc7 Qcqw Qcqx.
Import QdPM QdPN QkD QdP3 QdOp.
Import QcrV.
  Import Q2S Qcqy Q00 QQz QMl Qaz QbZ Q0z QkH.
Local Opaque source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy0 bo rcs j).
Local Abbreviation Inv0:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhz:=(Yhz bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKT O item bs arr tx msg Yhz.
Hypothesis Facts:YjEK O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside Yhz a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside Yhz a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDf s l P ->reached YtC s q u ->YR4 q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yao u bo 40 l/\YDf u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold YtC in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya5 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YR4 outside_transaction q1=true).
{ unfold YwE in E1;inversion E1;subst;[eapply YeP;[exact Closed|exact(proj1 M:code(dec_clock s)=Yi)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaU _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 M:code(dec_clock s)=Yi)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(YwE,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;destruct(YfDO(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);refine(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M)_ _ New Next eq_refl); [rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yn6 YwE=true)_ _ Run);exact Bo0|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yl in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(YwE,_)=(Some panSem.Continue,_) |- _=>exact(YE5 YwE eq_refl _ _ H)end.
Qed.
Lemma YlVA z hp u:Inv0 z ->reached Yb4 caller receipt_rows z ->Yn z hp ->reached receipt_rows z YwE u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 raw/\ YDf u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_&No).
destruct(Ya5 _ _ _ _ Inside)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(YaU _ _(proj1 raw_push_closed)_ _ _ _(YfB _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Ydf z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjDV Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhz b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydf z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhz raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhz rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhz stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhz sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YZ0 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhz bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QdOo.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOo.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Lemma row_at u:reached Yb4 caller YwE u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 raw/\ YDf u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y5z YtS YR4 outside_transaction(proj1 raw_push_closed)_ _(proj1 raw_loop_receipt_path)caller u YwE(proj1 Mc)At eq_refl)as(z&Path&Inside).
pose proof Storage as St.
pose proof(YjGQ O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr&_&Early0&_).
assert(B:Before z).
{ refine(Ykta YWD before_leaf YtS YZl Yb4 caller Before(proj1 Mc) (YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j) (YjDb O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0) (YjDd O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)Yb4 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }
destruct St as(_&Fre&_&Rows&_).
destruct(YjDN O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp&H&_).
exact(YlVA O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B(cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End Qdjn.
Module Qdjo.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qaz Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 QaL Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qbo Qdu QbBK QahK ProtectedGlobal Qcrr QbM Qac QcmF QcmD QaT Qas Qau Qg7 QccK Qab Q0s QbH Qbp QOS Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL Qkp QcrX Q5h QcrY Qd0b.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai QaM QaW Qav QA4 Qa5 QkD Qbv QbS Q6D Qaf Qcqj.
Import Basic HostMemory.
Import QcK QcL Qgf Qxp Qdk QeT IRBackCapBuilderShift.
Import QdOo QdOp QdPL QdP3 Q7h QdPM QdPN QdPO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdjn Qdjj QQz Q00 QdPQ QkD Qaz QbZ QWQ Qbo QA4 Qkp QOS Qav QaP QaL QMl.
Definition YlVB:=match enclosing_on_spine YtS YR4 YktZ Yd4 with Some p=>p|None=>panLang.Skip end.
Definition YlVC:=match YlVB with Seq _ q=>q|_=>panLang.Skip end.
Example log_sites:enclosing_on_spine YtS YR4 YktZ Yd4=Some YlVB/\ spine_clear YJD YtS Yd4=true/\ YlVB=Seq YtC YlVC/\excludes_site YR4 YktZ YlVC=true/\ forallb(YaF YR4 YktZ)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message YR4(fst(snd(snd item))))(functions guestAst)=true/\ owned after_message YR4 QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:YeM after_message QG.entry_call=[Yd4].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start YwE u ->exists caller,reached QG.entry_call start Yd4 caller/\reached Yd4 caller YwE u.
Proof.
intros M At;destruct(YktR after_message YR4(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At(eq_refl:YR4 YwE=true))as(o&x&O&Ro&Inside).
pose proof(Yc3 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.
Lemma YlVD(caller u:S):mapped caller ->reached Yd4 caller YwE u ->reached Yb4 caller YwE u.
Proof.
intros M A;destruct log_sites as(L&Clear&B&Off&Cl).
destruct(Y5z YtS YR4 YktZ Cl _ _ L caller u YwE(proj1 M)A eq_refl)as(w&Path&Inside).
pose proof(Yktg YJD YtS _ w _ caller Path Clear eq_refl)as P1.
apply(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark YJD].
destruct(Ya5 _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply reached_trans;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(YaU _ _ Cl YlVC x YwE u(YfB _ _ _ _(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))Edge)Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem YlVE input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Ykrx start lower ->forall u,reached QG.entry_call start YwE u ->exists bo raw(Q:footprint),Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 raw/\ YDf u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller&At&Inside).
destruct(YksJ start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&_) &_&_).
rewrite<-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller D M Base At U P World Layout Storage Pk _ u(YlVD caller u(path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem YlVF:Yjy YtC YlUt.
Proof.
refine(Ykjj 14 _ _ _).
- refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(YlVE input ctxt s0 k 0 D(fun p s r t A E=>Ykjk 14 s0 k p s r t Late A E)U1 P1(Ykrz input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold YtC in J;rewrite YaR in J;cbn[work_layer]in J;unfold Yan in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;try solve[injection J as<-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as<-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as<-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V(dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(YlUu s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End Qdjo.
Module Qdjp.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcE Qb7 Qf4 Qak Qe4 QbS QiD Qfy QcK QcL Qgf QuH QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QbS QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi SiteTracker Qaq.
Import QgO QcF Qdk QeT.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 QdRB QaH QxB QdRD QdRL QdRK QdRM QdRO QdRV QdRh QaM QdRi QdU8 QdTr.
Definition YlVG p f:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)p s ->forall q x args b ls rt,lreach p s q x ->YN q f args ->QJ.entry_call x f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))).
Theorem YlVH flag:YlVG Yaf(edit_f flag).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw) (Yad _ _(Yl6 1 _ Ycw)(Yl6 1 _ YeF)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)en Root q e args b ls rt L H E t R.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+1)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(Yl0l input ctxt s0(k+1)0(YdT 1 en)D U1 P1 Res(Yi4 1 _ _ _ _ Root)ltac:(change(1<=clock en+1);lia))as(first&bo&arr&pl&rows&n&bs&ws&Init&Body&Input&Mf&Output&Low&Sponge&Bo&Arr&Code&_).
destruct(Yi8c flag en e q args L H)as(mid&tail&Fresh& -> &Way).
pose proof(QcF.YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)H E)as Call.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Call R))_ rr tt w Run NT Work)|vm_compute;discriminate].
pose proof(Yi4 1 _ _ _ _ R)as Raised.
assert(Ne:clock e<>0)by(destruct E as(? &_&_&T);exact T).
assert(Above:reached b(set_locals ls(dec_clock(YdT 1 e)))clear_storage(YdT 1 t))by(rewrite YkN8 by exact Ne;exact Raised).
exact(Yl0i flag tail b ls rt(YdT 1 t)input ctxt s0(k+1)first(YdT 1 en) (YdT 1 mid) (YdT 1 e)1 bs pl rows n bo arr ws D U1 P1 Init(fun u v r Ru Run Tv G=>Body u v r Ru Run ltac:(lia)G)Input(Yi4 1 _ _ _ _ Root) (YZ6 1 _ _ _ _ Fresh ltac:(discriminate)) (Yl18 _ _ _ _ _ Way)ltac:(change(1<=clock e+1);lia)Mf Output Low Sponge Bo Arr Code(more_entry 1 _ _ _ _ _ _ E)Above ltac:(change(1<=clock t+1);lia)).
Qed.
End Qdjp.
Module Qdjq.
Import QcVJ Qss QDr.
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
Import QgL QSS Qbkz Qbfg Qbf6 QdA Q1B Qas QT QU Qan Qah QQ QbM Qac Qai QJ QbX Qab Qaj QcR6 Qmq Qfp Qpf QnN QY QN QG Qay Qaf.
Open Scope N_scope.
Import Qlf QjE Qau QJ QIS QJk QcF QFH QgO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab Qaf QJ QY Qbs Qak QN.
Import QTy QU QGf QBp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qh6 QdRn QdRl QdRm Q8t Qcqo Qa5 QbX QkD.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRo QdLI QdRk QdRj QdLM Qcqb.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import Qcqu Qcqa QdRp QdRr QdRu QdRt Q3C SiteTracker QcrX Qcqs Qcqm QdS6 QdRq Q6D.
Import lemmas.
Import Qaq Qcqq Qcr Qan QRO Qaj Qaw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qak Qe4 Qfy QcK QcL Qgf QuH QvS Qy4 QwR QXI.
Open Scope N_scope.
Import QcO Qic Qai QdJ2 QdQm QdQl QdQo QdIi QdIW QdQi Qaf QdQt QCN Qab QMw QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker Qaq.
Import QgO QcF Qdk.
Import FrameIterationWork Qa4 QdR6.
Import words.
Import QdR8 QdRA QdRB QdRi QdRV.
Import finite_map.
Import Q6D QdOp QdP3 Qa5 QU QdRv Qd97 Qd7t Qab.
Import words.
Import QdS5 QdSF QdS9.
Import Qdhk QdRq QdS4 QdS6 QdRx QFQ IRBackCapBuilderShift.
Import Qdhl Qdjp Qdhj QdTr.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YWe bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YB QG.entry_call start 0.
Hypothesis P:YA QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yd4 caller.
Hypothesis Work:Ya6 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjDW O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb4 caller q x ->lreach Yd4 caller q x ->CreditInv x ->YN q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\YyB start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(Qcqu.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(YbD _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbD _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex))Here En)as At.
pose proof(YJ _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex)))as C.
destruct(Yl1P input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKT O item bs arr tx msg(Yy0 bo rcs j).
Hypothesis Scratch:Yb6 caller Yc1 Yc0 YG.
Lemma credit_first(x y:S):reached Yb4 caller sender_credit x ->lreach Yd4 caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QRO.sender_operand;Yipv "gra"]).
destruct(YjCg(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YN sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjDd O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yac _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjBM O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl1U create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl1S input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem YlVI q x args b ls rt:Pk caller ->L caller ->lreach Yd4 caller q x ->YN q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YWD ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YJ _ _(proj1 mapped0)_ _ Rc) (conj(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(Qdhj.paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Theorem credit_ready_work:ready_work false.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts)caller Rc(out&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&outer&src&Addr& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out0&del&Work&Layout&Storage&Q&_) &Top&Own&Live)q x args b ls rt Lex Here En.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
pose proof(proj2(proj1 Layout))as High.
refine(YlVI O ws item bs pl rows n bo arr tx log buf msg fence first Layout(w2n out+96)outer src ltac:(lia)ltac:(lia)input ctxt s0 k caller D U P Rc Work be0 rcs skey fee j(proj1(proj2(proj2 Storage)))_(proj1 Storage)q x args b ls rt Q Live Lex Here En).
intros a len I;exact(proj1(proj2 Storage)a len(or_introl I)).
Qed.
Theorem YlVJ:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)Yaf en ->forall q e args b ls rt,lreach Yaf en q e ->YN q(YIg false)args ->QJ.entry_call e(YIg false)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(Ybk _ _ _(Yad _ _ Yl1b(Yl6 13 _ credit_ready_work))).
intros input ctxt s0 k(Joint&W)en R q e args b ls rt L H E.
destruct(Yl1O false en e q args L H)as(site&body&ps&sh&val&u&Path&Call&Run&Sh&Shape&Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)Yd4 caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W(YdT 13 caller)(Yi4 13 _ _ _ _ Rc)(Yl1u _ _(Joint caller Rc))q(raised 13 e)args b ls rt(YjTZ 13 _ _ _ _ Tail)H(Ykjf 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs&_&_&Tick);rewrite(Ykje 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step(raised 13 y)(YxA 13 _ _ _ _ Ry)r(raised 13 t)n(YDG 13 _ _ _ _ Ev N)N _).
rewrite Y6t;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End Qdjq.
Module Qdjr.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE Qbw QgL QbfY Qas QZ QT QU QD4 Qdv QPT QcGj QlD Qan Qah QaE QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq QT1 QcPf Qfp Qs5 QDh Qj5 QY QN Qdf QG Qay Qco QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl5.
Import QdRS Qh6 QdLI QgO QdLM SiteTracker Qa7 Qaq.
Lemma nonce_locals ls rt(key:word 64):lookup_code Yi(strlit "increment_nonce") [ValWord key]=Some(Yh guestFn_increment_nonce,(ls,rt)) ->FLOOKUP ls(strlit "amount")=None/\ FLOOKUP ls(strlit "h")=None.
Proof.
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_&&_)%bool;[|discriminate].
intros[= <- <-];split;vm_compute;reflexivity.
Qed.
Import QdTw.
Theorem priced_creation_nonce stamp input ctxt initial k(entry marked:S)q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YeH st ->reached YeH st creation_body entry ->Ya entry(strlit "msg")msg ->YDo entry bs tx log msg fence first owns ->Yaw entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->w2n YG<=w2n bs ->lreach creation_body entry q marked ->YN q(strlit "increment_nonce")args ->QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->Yda stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->QdTr.cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Init)Route)as M.
destruct(Yl0q _ _ _ _ _ _ _ M Msg Storage Path Here)as(z&AtZ&Execute&AtMark& -> &Data&Dom&Byte&Named).
clear Path Here.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yhnl entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y6d z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Yda stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YuB stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YIp entry z Data Dom Byte Links)as W.
pose proof(YvC z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y6l z marked _ _ Execute)as(pc&ls&sh&rv&fin& (argv&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YoH z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiS2 stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YUG en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yci en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YoH fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YmC creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ Route V))). }
exact(QdTs.Yl5d _ _(MarkBuilderWalkWriter.attempt_writer_destroys stamp nonce_rest account_reach(fun _=>false)MarkBuilderWalkAccounts.nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Amount Tu Arg(or_intror Ku)J Sponge(fun _ _ _=>N.le_0_l _) (pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf))).
Qed.
End Qdjr.
Module Qdjs.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE QgL Qas QT QD4 QlD QaE QaM QcU QdV QbR9 Qkm QJ QcTW QcTi Qmq Qagk Qfp Qs5 QDh Qj5 QY QN QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl5.
Import Qh6 QdLM SiteTracker.
Import QdRT QdRB QdRQ QdRP QcxU QcL Qdk QeT QuH QcE Qb7 QbS Qaw QaX Qbx Qdjp Qdjr.
Theorem covered_creation_nonce:YlVG creation_body(strlit "increment_nonce").
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw) (Yad _ _(Yl6 3 _ Ycw)(Yl6 3 _ YeF)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+3)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Yl0o input ctxt s0(k+3)1(YdT 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yi4 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry).
destruct Entry as(_&Sp&Pl&_& (BL&Lb&Ba&Atx&_) &_&Key&_&_&_&Msg&Seed&Links&_& (ws0&kb&X&Old) &_).
destruct(YYM bs pl rows n bo arr tx log buf msg fence first ws0 kb X(YdT 3 c)Old)as(stamp&Pin).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct(Yl0n _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(YdUV _ _(proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick)DC)))as Route.
assert(LX:w2n log+YP<=w2n tx)by lia.
exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st D U0 P0 Init Route Msg(Yhph(YdT 3 c)c _ _ _ _ _ _ _ eq_refl Seed) (YIp(YdT 3 c)c eq_refl eq_refl eq_refl Links)BL ltac:(lia)ltac:(lia)ltac:(lia)L H E(pinned_frame stamp(YdT 3 c)c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin)e R).
Qed.
End Qdjs.
Module Qdjt.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QQ QJ QY Qf4 Qe4 QiD Qfy QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO Qic QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdQo QdIi QdIW QdQi Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp QdQt QCN Qab QMw QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker Qaq.
Import QgO QcF Qdk.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 QdRB QdRC QaH Qdg QxB QdRD QdRQ QdDY Qkm Qqf Qaj QaL Qdj QZ.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Lemma creation_direct_memory(c x:S)q args:mapped c ->lreach creation c q x ->YN q(strlit "destroy_storage")args ->Yx x=Yx c.
Proof.
intros M L H.
cbv[Yh guestFn_process_create_message body]in L.
destruct(Qkm.Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&_&_&Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QdEk.YXb c _ _ b ls rt YbAR M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QdDY.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&_&_&Tail).
destruct(QdDY.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z&_&Later)].
- destruct(QdDY.lreach_plain _ _ _ _ _ First)as(_& ->).
exact(Yl0Q _ _ _ Run).
- pose proof(QdDY.Yk3i _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Import Qdjp QdU8.
Theorem direct_creation_destroy:YlVG creation(strlit "destroy_storage").
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw Yl0p)).
intros input ctxt s0 k((M&_) &Empty)c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(Yaa _ _ _ _ L)as Lex.
pose proof(YJ _ _(proj1 Mc)_ _ Lex)as Cx.
destruct(Ykhq x args b ls rt Cx E)as(-> &_).
destruct(YjOw(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_& ->).
pose proof(reached_trans _ _ _ _ _ _ R(QcF.YbD _ _ _ _ _ _ _ _ _ Lex H E))as Site.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M Site _ rr tt w Run NT Work)|vm_compute;discriminate].
destruct(Empty c R)as(tx&tab&Ts& (Access&Slot) &Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ Yao x tx 32 tab/\Yep x tab).
unfold Yao,Yep,Yl;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End Qdjt.
Module Qdju.
Import Qss.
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
Import extra.
Import alist.
Import Qbj9 Qb3 Qui Qas QZ QT QU Qv8 QaE QQ Qac QJ Qab Qmq QFe QcWS QcTU Qfp QY QN Qbs Qco Qlf QjE Qau.
Import words alignment.
Import QbLt QbLv Qab Qae QcQH Qb3 QgL Qay Qdv Qac QZ QT QU Qcu Qaa Qao QaG QQ QJ QY QN QG Qbs Qco QcWO QcWP QcWR QcWT QcTU Qfp Qas QbX Qai QaE.
Import SourceAllocation.
Import SourceSemantics.
Import Qah QJk QIS Qav Qa7 QdA QcF Qxw QgO QGf QdLI Qss Qb3 Qas QZ QT QU Qaa QbAb QaE QQ QJ QFe Qfp Qs5 QN Qbs Qco Qlf QjE Qau.
Import Qbgh Qbj9 Qjw SiteTracker Qcu QaG Qao QcTU.
Import QBp QdLB QdLC QdLJ QdLK QdLL QdLM QdLN QdLO QdLP QdLD QdLQ Qh6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Import QdRW QgO QcPf Qcks QSj.
Example direct_finish_closed:excludes_site Yls Yl0u create_body=true.
Proof. vm_compute;reflexivity. Qed.
Import QdTx.
Section TrackCache.
Context(cacheTag:Ygj).
Theorem root_finish_destroys input ctxt s0 k dd lower(en:S)child bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YeH dd ->reached YeH dd create_body en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya6 start ws ->YbF en log ->Ya en(strlit "child")child/\ Ya en(strlit "msg")msg ->YF en child ->YH child ->Yaw en ->install_key bs msg tx fence first en ->Yym en msg ->late_run lower create_body en ->Yda cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->QdTr.cheap_destroys create_body en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn(Hc&Hm)A Fr Links Saved Placement Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(QdTs.Yl5d _ _(QdTs.cheap_through finish_names Yl0u create_body en(proj1 finish_closed)direct_finish_closed(proj1 Me)_)).
intros f c x args b ls rt N Ac Here En.
unfold finish_names,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&Gap&Fits&_&_&_&_&_&_&_&Fit).
destruct(create_tail_reached en x c args child msg Me A Hc Hm Ac Here)as(len&cc&V1&V2&Narg&Small&Size&Msg1&_&Fee).
pose proof(path_mapped _ _ _ _ Me V1)as Mcc.
assert(Hcc:Yn cc hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> &Code&Len&Bound&Heap&Gl& (m0&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as<-.
set(x0:=set_locals ls(dec_clock x))in*.
assert(At:reached create_body en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(YZI en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(Ygpr en cc x0 child _ Fee Gl High)as(Safe&Wd).
assert(Pass:Ycb en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(Y8S en x0 bs tx msg fence first _ _ Q0 Q0(fun _ _ I=>or_introl I)Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct Saved as(key0&wide&Slot&Tables&Query).
destruct(Placement key0 Slot)as(Ak&Lk).
pose proof(Y6d en bs tx msg fence first wide key0 Tables Ak Lk Query)as Held.
assert(MsgSame:Yl x0 msg 32=Yl en msg 32).
{ destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
unfold Yl;apply W0;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiRP cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(YuA en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:YbF x0 log)by exact(YmC create_body en _ x0 log(proj1 Me)ltac:(split;reflexivity)At Jn).
refine(MarkAccessAny.set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X D Base U P Rd(reached_trans _ _ _ _ _ _ Rf At)BL LT Work Jx(Yci en x0 bs tx msg fence first key Pass Held)Code Len Addr Lx(late_reached _ _ _ _ _ Late At)Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End Qdju.
Module Qdjv.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgL Qas QZ QT QU QD4 Qdv QlD Qah QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq Qfp Qs5 Qj5 QY QN QG QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf Qcl5.
Import Qh6 QdLI QgO QdLM SiteTracker.
Import QdRT QdRB QdRQ QdRP QcxU QuH Qai Qaw QaX Qa7 Qaq.
Import QdRW QdRe QdRf QdBS Qckr Qckt QdBK QjE QSj Qab Qag QbX ProtectedGlobal QZ Qao QcF QaG QhU QdEk.
Local Abbreviation finish:=(Yh guestFn_create_finish).
Lemma bind_child_finish(s:S)ls rt child msg:code s=Yi ->Ya s(strlit "child")child ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]finish ls rt ->Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch Ms(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch,Ms in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-;reflexivity|discriminate L].
Qed.
Import QdTr Qdju.
Theorem priced_root_deposit input ctxt s0 k d(s x:S)q args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YeH d ->reached YeH d Yjc s ->lreach Yjc s q x ->YN q(strlit "create_finish")args ->QJ.entry_call x(strlit "create_finish")args b ls rt ->Yl15(YdT 2 s) ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros D start U P Init Path L H E(child&msg&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&wide&Ch&Ms&Fr&Geo&J&Owned&Room&Data&Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Init Path))as Map.
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(QdBS.finish_tail s child msg Map Ch Ms q x args Visit H)as(-> &Cu&Mu&Ex).
pose proof(path_mapped _ _ _ _ Map Visit)as Mx.
pose proof(QdEk.YXb x _ _ b ls rt finish Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Path(QcF.YbD _ _ _ _ _ _ _ _ _ Visit H E))as Route.
assert(Act:YF en child).
{ change(YF(Yj x)child);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord child)s))(strlit "ev")=Some(ValWord child)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Je:YbF en log).
{ pose proof(YmC Yjc s finish en log(proj1 Map)ltac:(vm_compute;split;reflexivity) (QcF.YbD _ _ _ _ _ _ _ _ _ Visit H E)J)as Je;exact Je. }
destruct(Yiub bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(YdT 2 s)en child Map Geo Owned Room Ex Data)as((Links&world&kb&X&Old) &_&Key).
destruct(YYM bs pl rows n bo arr tx log buf msg fence first world kb X en Old)as(stamp&Pin).
pose proof Old as(_&item&address&L0& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y75 input ctxt s0 k d D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Geo as(BL&Lb&Ba&Atx&_).
refine(root_finish_destroys stamp input ctxt s0 k d 0 en child bs pl rows n bo arr tx log buf msg fence first world kb X D(Yac _ _ _ D)U P Init Route BL ltac:(lia)Work Je(conj(bind_child_finish x _ _ _ _(proj1 Mx)Cu Mu E)(Yjx9 x _ _ _ _ _(proj1 Mx)Cu Mu E))Act Fr Links Key _(fun _ _ _=>N.le_0_l _)Pin).
exact(YI9(YdT 2 s)en msg ltac:(unfold Yl;now rewrite(f_equal(@memory _ _)Ex:memory en=memory s))Place).
Qed.
End Qdjv.
Module Qdjw.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QT QD4 QlD QaM QcU QdV QbR9 Qkm QJ QcTW QcTi Qmq Qagk Qfp Qs5 Qj5 QY QN QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl5.
Import Qh6 QdLM SiteTracker.
Import QdRT QdRB QdRQ QdRP QcxU QcL Qdk QeT QuH QcE Qb7 QbS Qaw QaX Qbx QdRg QdRe QdRW QdRV QdR6 Qdjp Qdjv.
Theorem covered_creation_finish:YlVG creation_body(strlit "create_finish").
Proof.
unfold YlVG.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw) (Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct(Yl0n _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(YdUV _ _(proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick)DC)))as Route.
destruct(Yl0t c x q args L H)as(post&FromC&InTail).
pose proof(reached_trans _ _ _ _ _ _ Root FromC)as Visit.
pose proof(Yl16 input ctxt s0(k+2)0(YdT 2 post)D Meter U1 P1(Yi4 2 _ _ _ _ Visit)ltac:(change(2<=clock post+2);lia))as Data.
exact(priced_root_deposit input ctxt s0 k st post x q args b ll rt D U0 P0 Init(reached_trans _ _ _ _ _ _ Route FromC)InTail H E Data e R).
Qed.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
End Qdjw.
Module Qdjx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qf4 Qe4 QiD Qfy QcK QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker Qaq.
Import QgO Qav QcF Qdk.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbEl Qcf QdR8 QdRB QdTr Quf.
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Definition outside_price(start:S)p(s:S):=cheap_destroys p s.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Lemma YlVK:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)driver).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw YvO)).
intros input ctxt s0 k((M&_) &A)s Root e Way.
destruct(Yb4E _ _ _ _ Root Way)as[E|[E|[E|[E|(h&H&R)]]]];try discriminate E.
intros r t n Ev NT W;exact(A h H e r t n R(path_mapped _ _ _ _(path_mapped _ _ _ _ M H)R)Ev NT W).
Qed.
Definition route_price(start:S)p(s:S)f:=forall q x args b ls rt,lreach p s q x ->YN q f args ->QJ.entry_call x f args b ls rt ->outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:Yls clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names:mapped s ->routes p names=true -> (forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(YfVI _ _ _ _ Visit)as[L|(q&x&f&args&b&ls&rt&L&H&E&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YKG _ _ _ _(lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(YeP _ _ Yl0P x f args b ls rt C E A)as Ex.
pose proof(YaU _ _ Yl0P b(set_locals ls(dec_clock x))_ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:mapped start ->reached QG.entry_call start p s -> (exists ps sh,FLOOKUP Yi f=Some(ps,(b,sh))) ->outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(Yaa _ _ _ _ L))as A.
pose proof(QdEk.YXb x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _(QcF.YbD _ _ _ _ _ _ _ _ _ A H E)).
Qed.
Lemma route_depth0_prepare start:mapped start ->outside_body start(Yh guestFn_set_delegation) ->outside_body start(Yh guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_depth0_prepare)s[strlit "set_delegation"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "set_delegation") (Yh guestFn_set_delegation)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_frame_prologue start:mapped start ->outside_writer start(Yh guestFn_frame_prologue)(strlit "move_ether") ->outside_body start(Yh guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_prologue)s[strlit "move_ether"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->outside_body start(Yh guestFn_frame_prologue) ->outside_body start(Yh guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_start)s[strlit "frame_prologue"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "frame_prologue") (Yh guestFn_frame_prologue)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_process_message start:mapped start ->outside_body start driver ->outside_body start(Yh guestFn_frame_start) ->outside_body start(Yh guestFn_depth0_prepare) ->outside_body start(Yh guestFn_process_message).
Proof.
intros M Driver H1 H2 s R.
refine(outside_routes start(Yh guestFn_process_message)s[strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "run_frames") (Yh guestFn_run_frames)M R ltac:(vm_compute;do 2 eexists;reflexivity)Driver).
- exact(delegate_body _ _ _(strlit "frame_start") (Yh guestFn_frame_start)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(delegate_body _ _ _(strlit "depth0_prepare") (Yh guestFn_depth0_prepare)M R ltac:(vm_compute;do 2 eexists;reflexivity)H2).
Qed.
Lemma route_process_create_message start:mapped start ->outside_writer start(Yh guestFn_process_create_message)(strlit "create_finish") ->outside_body start(Yh guestFn_process_message) ->outside_writer start(Yh guestFn_process_create_message)(strlit "increment_nonce") ->outside_writer start(Yh guestFn_process_create_message)(strlit "destroy_storage") ->outside_body start(Yh guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start(Yh guestFn_process_create_message)s[strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->outside_body start(Yh guestFn_process_create_message) ->outside_body start(Yh guestFn_process_message) ->outside_body start(Yh guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start(Yh guestFn_process_message_call)s[strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_create_message") (Yh guestFn_process_create_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
Qed.
Lemma route_process_transaction start:mapped start ->outside_writer start(Yh guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->outside_body start(Yh guestFn_process_message_call) ->outside_writer start(Yh guestFn_process_transaction)(strlit "increment_nonce") ->outside_writer start(Yh guestFn_process_transaction)(strlit "create_ether") ->outside_writer start(Yh guestFn_process_transaction)(strlit "set_account_balance") ->outside_body start(Yh guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start(Yh guestFn_process_transaction)s[strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->outside_body start(Yh guestFn_process_message_call) ->outside_body start(Yh guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_process_unchecked_system_transaction)s[strlit "process_message_call"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
End Qdjx.
Module Qdjy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qf4 Qe4 QiD Qfy Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker.
Import QgO QcF.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhh QdR8 QdR9 QdRA QdRB QdRi QdRV Qcd.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import QdTr Qdjx.
Lemma child_price(start s:S):mapped start ->outside_body start driver ->reached QG.entry_call start YY6 s ->outside_price start YY6 s.
Proof.
intros M Driver R e At.
destruct(YnS _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdEk.YXb x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(Driver _(QcF.YbD _ _ _ _ _ _ _ _ _ Ac Here En)e(reached_trans _ _ _ _ _ _ Inside At)).
Qed.
Definition root_move(start:S):=forall x en,reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->clock en+2<=clock x ->route_price start prologue en(strlit "move_ether").
Theorem move_of_root start:mapped start ->outside_body start driver ->root_move start ->outside_writer start prologue(strlit "move_ether").
Proof.
intros M Driver Root en Visit q u args b ls rt L H E e R.
destruct(Yl0N start en(proj1 M)Visit)as(st&At&Eq&T&From).
destruct(Yl0M start st(proj1 M)At)as(x&Ex&Tx& [Launch|(Child&Into)]).
- exact(Root x en Launch Visit(eq_trans Eq Ex)ltac:(lia)q u args b ls rt L H E e R).
- pose proof(QcF.YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)H E)as Call.
exact(child_price start x M Driver Child e(reached_trans _ _ _ _ _ _ Into(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ Call R)))).
Qed.
End Qdjy.
Module Qdjz.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QZ QT QU QD4 QlD QaM QdV Qac QbR9 Qkm QJ QcTW QcTi Qmq Qfp Qs5 Qj5 QN QG QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf Qcl5.
Import Qh6 QgO QdLM SiteTracker.
Import QdRT QdRB QdRQ QdRP QcxU QcK QcL Qdk QcE Qb7 Qaw QaX.
Import QdRW QdRe QdRf QdBS Qckr Qckt QdBK QjE Qab Qag QbX ProtectedGlobal QZ Qao QcF QhU QdEk.
Import QdRy QGc QGb QaW QwL Qbg QsE QcTV QAS Qat QnX QdS2 QdS1 QdRV QdR6 QdRi.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import QdTy.
Theorem prepared_priced:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)move en ->forall msg src dst,Yl1c en msg ->Yl en msg 16=panSem.Word src ->Yl en msg 32=panSem.Word dst ->Ya en(strlit "sender")src ->Ya en(strlit "recipient")dst ->QdTr.cheap_destroys move en).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&M&Sites&_)en Pro msg src dst(bs&pl&rows&n&bo&arr&tx&log&buf&fence&first&sender&recipient& (ws&kb&X&Old) &BL&LT&Live&J&From&To&SR&RR)A B Snd Rcp.
unfold start_setup in D.
rewrite A in From;injection From as<-.
rewrite B in To;injection To as<-.
destruct(Yf6(set_clock k s0)M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as(U&P).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&d&Q&Init&Route).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof Old as(_& ? & ? &L0& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y75 input ctxt s0 k d D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct Old as(_&item&address&inner&Placed&_&JGap&_&Rows&Sep).
assert(Gap:YrO log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(YiRX input ctxt s0 k d move en bs pl rows n bo arr tx log _ msg fence first D Init Route(proj1 Live)J)as(High&Order&Buf&_&_&Cap).
pose proof(proj1 Live)as(? & ? & ? & ? &_&_&_&_&_&_&_&_&BG&_).
destruct(YFw input ctxt s0 k d D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ d _ en C(proj2 block_pointer_after_init)Route)),B' in BG;injection BG as ->.
exact(QdTs.Yl5d _ _(MarkBuilderWalkTransfer.transfer_destroys_any input ctxt s0 k ws item inner en 0 buf address(w2n tx)kb bs pl rows n bo arr tx log msg fence first src dst D Pro Work Gap High(conj Rows Placed)Live U P(fun _ _ _=>N.le_0_l _)Sponge Snd Rcp SR RR Order Buf BL LT J Cap)).
Qed.
End Qdjz.
Module Qdk0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcE Qb7 Qf4 Qe4 QaJ QbS QiD Qfy QcK QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QbS QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YES Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker.
Import QgO QcF Qdk QeT.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import QdR8 QdRA QdRB QdRi QdRV.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import QdRy QdRz QdS0 QdS1 QcT7 Qiu Qfa Qbm QcHG Q5M Qbj Qab Qaw QdRD QeT Qdk QZ QbS QcE Qb7 QU.
Import finite_map.
Local Abbreviation move:=(Yh guestFn_move_ether).
Definition prepared_move(en:S):=exists msg src dst,Yl1c en msg/\ Yl en msg 16=panSem.Word src/\Yl en msg 32=panSem.Word dst/\ Ya en(strlit "sender")src/\Ya en(strlit "recipient")dst.
Import Qdjy QdTr Qdjp Qdjz Qdjx.
Theorem move_of_prepared:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)move en ->prepared_move en ->cheap_destroys move en) ->covered_starts(fun _ _ s0 k=>root_move(set_clock k s0)).
Proof.
intro Cheap.
refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Ygd Ycw)YeF)Cheap)).
intros input ctxt s0 k(((D&Facts) &Meter&_) &Pay)x en Rx Ren Eq Time q u args b ls rt L H E e R.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &Setters&Auth&_).
destruct(YiQ4 input ctxt s0 k x 0 D U P Setters(proj1 Auth) (N.le_0_l _)Rx)as(ev&rec&Root&Gap&_&Fr&Floor).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ L))as T.
pose proof E as(? &_&_&Ne).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(Yl1h input ctxt s0 k 1 x en ev rec D U2 P2 Sys Tx Res(YiC _ _(YiC _ _ Setters)) (Ym2 _ 0 2 ltac:(lia)Auth)ltac:(lia)Rx Ren Eq Root Fr Floor Gap)as(msg&Link&Msg).
pose proof(path_mapped _ _ _ _ M Ren)as Men.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals en=globals x);exact(proj1 Root)).
pose proof(Ycn en ev 112 Men Fr ltac:(lia)eq_refl)as Dom.
destruct Msg as[Zero|Prep];[exfalso;exact(Yl1i en u ev msg q args Active Dom Link Zero L H)|].
pose proof Prep as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &src&dst&_&_&_&_&_&From&To&_).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(YhpE en u q args b ls rt ev msg src dst Men Visit H Active Dom Link From To E)as(-> &Sender&Recipient).
pose proof(QcF.YbD _ _ _ _ _ _ _ _ _ Visit H E)as At.
pose proof(Ydaj en u q args(proj1 Men)Visit H)as Data.
set(st:=set_locals ls(dec_clock u)).
assert(Mem:memory st=memory en)by exact(f_equal fst Data).
refine(Pay st(reached_trans _ _ _ _ _ _ Ren At)_ e R).
exists msg,src,dst;refine(conj(Yl1f en st msg(f_equal snd Data) (eq_trans(proj2(path_mapped _ _ _ _ Men At))(eq_sym(proj2 Men))) (reached_byte_order _ _ _ _ At) (fun a _=>f_equal(fun m=>m a)Mem)Prep)_).
unfold Yl in From,To|-*;rewrite Mem;auto.
Qed.
Theorem YlVL:YlVG(Yh guestFn_frame_prologue)(strlit "move_ether").
Proof.
assert(V:covered_starts(fun _ _ s0 k=>root_move(set_clock k s0))).
{ refine(move_of_prepared _). refine(Ybk _ _ _ prepared_priced).
intros input ctxt s0 k Paid en Visit(msg&src&dst&Prep&From&To&A&B).
exact(Paid en Visit msg src dst Prep From To A B). }
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ YlVK V))).
intros input ctxt s0 k((M&_) &Driver&R);exact(move_of_root _ M Driver R).
Qed.
End Qdk0.
Module Qdk1.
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
Theorem YlVM:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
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
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ Call(Yad _ _ live_writer(Yad _ _(YlVH false)(Yad _ _ YlVJ(YlVH true))))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
Qed.
End Qdk1.
Module Qdk2.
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
Import QT QaP QJ QaT QkC QbY QaEx Qh5 Qab.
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
Import Qe4 Qfy Qbb Qao Qa6 QuX Qab QbZ QaR QfR QT.
Import FrameIterationWork QJ Qbr.
Import QdX Qfb Qik Qga Qoe QkI Qgf QdK9 QdJ8 QdJY QdJN QdOh QdOl QcM QdhA QG8.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdhB QFd QdTr.
Definition YlVN:= (strlit "destroy_storage",Yir)::signed_list.
Definition YlVO:=List.map strlit["destroy_account";"modify_state_commit";"clear_account_preserving_balance";"create_ether";"increment_nonce";"move_ether";"set_account_balance";"set_code";"create_finish";"frame_prologue";"frame_start"].
Definition YlVP:=Eval vm_compute in List.fold_left signing_step YlVO YlVN.
Lemma marked_checked:List.fold_left signing_step YlVO YlVN=YlVP.
Proof. vm_cast_no_check(eq_refl YlVP). Qed.
Theorem YlVQ {F:Type} (root:prog 64)(start:state 64 F):cheap_destroys root start ->List.Forall(Ya0 root start)YrP ->List.Forall(Ya0 root start)YlVP.
Proof.
intros A G;rewrite<-marked_checked.
apply(Ypn signing_step(List.Forall(Ya0 root start)) (signing_step_ok root start)YlVO YlVN).
constructor;[|exact(signed_list_ok root start G)].
intros ps p sh D;vm_compute in D;injection D as _<- _.
intros u o v h R _;exact(A u R o v h).
Qed.
Eval vm_compute in List.map snd(List.firstn 12 YlVP).
End Qdk2.
Module Qdk3.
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
Import QT QaP QJ QaT QkC QbY QaEx Qh5 Qab.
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
Import Qe4 Qfy Qbb Qao Qa6 QuX Qab QbZ QaR QfR QT.
Import FrameIterationWork QJ Qbr.
Import QdX Qfb Qik Qga Qoe QkI Qgf QdK9 QdJ8 QdJY QdJN QdOh QdOl QcM QdhA QdOm QG8.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdhB QdTr Qdk2.
Definition YlVR:=List.map strlit["refill_frame_state_gas";"frame_halt";"frame_exception";"frame_start"].
Definition YlVS:=Eval vm_compute in List.fold_left signing_step YlVR YlVP.
Lemma YlVT:List.fold_left signing_step YlVR YlVP=YlVS.
Proof. vm_cast_no_check(eq_refl YlVS). Qed.
Definition Yh3:=Yh guestFn_frame_start.
Eval vm_compute in List.map(fun x=>Yi3 YlVS(strlit x)) ["frame_prologue";"frame_start";"frame_exception";"frame_halt";"refill_frame_state_gas"].
Theorem YlVU {F:Type} (root:prog 64)(start:state 64 F):cheap_destroys root start ->List.Forall(Ya0 root start)YrP ->List.Forall(Ya0 root start)YlVS.
Proof.
intros A G;pose proof(YlVQ root start A G)as L.
rewrite<-YlVT.
exact(Ypn signing_step(List.Forall(Ya0 root start)) (signing_step_ok root start)YlVR YlVP L).
Qed.
End Qdk3.
Module Qdk4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaO QJ QU QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6H QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QU Qb4 QQ QJ Qap QaO Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import Qbt QxN Qbf QdIp QbZ Qaz.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdO QU Qcr1 Qcr2 Qmv QmX Qcr0 QdIq Qb9H Qbu.
Local Abbreviation Yb1H:=(Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match Ydp(fun _=>None)YjEl with Some n=>n|None=>0 end.
Lemma prefix_round_checked:Ydp(fun _=>None)YjEl=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@Yb7 F YE YjEl prefix_round.
Proof. apply(Yeg(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(YjEl,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(YfF YjEl eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F)i:Ya s(strlit "i")i ->evaluate(YjEl,s)=(None,u) ->Ya u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(YasX(strlit "i")YjEl 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import QlD.
Definition YlVV {F} bound(s:state 64 F) (m:N):=mapped s/\exists i n,Ya s(strlit "i")i/\Ya s(strlit "n")n/\w2n n<=bound/\w2n i<=w2n n/\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound(s:state 64 F)n:mapped s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->Qb4.Ybr s(While Yb1H YjEl) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:YlVV bound s(w2n n-w2n(n2w 0:word 64)))by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64))with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _(Yn7 YE Yb1H YjEl(YlVV bound)prefix_round _ _ _ _ _ S0 E NT k W)_).
- intros a m v res u(Ma&i&x&Ai&An&Bx&Ix& ->)G Nz Pos Run Ok.
pose proof(Yeio a(Var Local(strlit "i")) (Var Local(strlit "n"))i x Ai An)as D.
pose proof(Yeim(w2n i)(w2n x)ltac:(lia)ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as<-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work(dec_clock a)res u j(Ma:mapped(dec_clock a))Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64))with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(YI _ _ _ _ Run(Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step(dec_clock a)u i Ai Run)|split;[|repeat split;lia]].
unfold Ya;rewrite(Ybf(strlit "n")YjEl eq_refl(dec_clock a)u _ Run I);exact An.
- change(YE(While Yb1H YjEl))with 4;change(w2n(n2w 0:word 64))with 0;nia.
Qed.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Qb4.Ybr(set_var k v s)q n) ->Qb4.Ybr s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Ypt k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Definition YlVW:N:=200000000000.
Theorem Yhww {F}(s:state 64 F)logs:mapped s ->Ya s(strlit "logs")logs ->Ylg s logs<=4294967296 ->Qb4.Ybr s(Yh guestFn_logs_encoded_bound)YlVW.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg s _ _(n2w 8)L)(Qbu.loaded_word _ _)Nread)as NE.
change(n=ValWord(Y8(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as<-.
refine(YxV _ _ _ _ 5 _ _).
+refine(prefix_scan_work 4294967296 _(Y8(memory s)logs 8)_ _ _ Small(N.le_refl _)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+intros w _ a b j _ _ J;rewrite YaR in J;cbn[work_layer]in J;injection J as<-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma YlVX {F} key sh f args tail a b(s:state 64 F)vs:extra.OPT_MMAP(eval s)args=Some vs -> (forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->Qb4.Ybr(set_locals ls(dec_clock s))p a/\ forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->Qb4.Ybr(set_locals(locals s|+(key,v))u)tail b) ->Qb4.Ybr s(DecCall key sh f args tail) (YE(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs)as[[p[ls rt]]|];[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res u]eqn:R.
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE p(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Paid res u j R ok J)as body_bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaB YE tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(Cont _ _ eq_refl o final z T good H)end.
injection W as<-;lia.
Qed.
End Qdk4.
Module Qdk5.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qaz Qap Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz Q1f Qtu Qms QzX QL1 Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK ProtectedGlobal QAP Qcrr QbM Qac QaT Qas Qau Qg7 QnN Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqs Qcqt Qcqu Qcqy Q7h QcrX QcrY.
Import QN QT QG QQ QJ QaM Q6D Qcqj.
Import Basic HostMemory.
Import QcL Qgf Qdk QeT IRBackCapBuilderShift.
Import QdOo Qdh1 Qdh3 QdPB QdOm QfO Qxe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import Qdh4 Qdk4 Qap Qcr2 Qcr8 QAP.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match YmB(Yi3 receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YE enc+(YlVW+rest_price).
Lemma receipt_computed:YmB(Yi3 receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F): (forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qb4.Ybr t(Yh guestFn_logs_bloom)56000000000000000000) ->YbY enc en rest rest_price.
Proof.
intro Bloom;refine(YQ3 enc en _ 2(YAO enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ydy,enc_work.
Qed.
Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YEx en logs safe ->YbY enc en rest rest_price ->Qb4.Ybr en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(YlVX(strlit "bound")One(strlit "logs_encoded_bound")_ rest YlVW rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y32 en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(Yhww entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(YjEt entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YI _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:Yjy enc receipt_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yksa Ycw YeF)));intros input ctxt s0 k(Facts&Callers).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdVL caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End Qdk5.
Module Qdk6.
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
Import QN QT QU QQ QaO QaP Qaa Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY QaO Qoz.
Import alignment.
Import Qhf QaM Qdu Qhl QfA Qbt Qap Qbf QkH QaW QG QmX QdK3.
Definition YlVY:exp 64:=Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))].
Definition ns_row:prog 64:=(Dec(strlit "ns")One(panLang.Load One(Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))])) (Seq(Assign Local(strlit "access_list_cost") (Op Add[(Var Local(strlit "access_list_cost")); (Op Sub[(panLang.Const(n2w 3000)); (panLang.Const(n2w 100))]); (Panop Mul[(Var Local(strlit "ns")); (Op Sub[(panLang.Const(n2w 2100)); (panLang.Const(n2w 100))])])])) (Seq(Assign Local(strlit "tokens_in_access_list") (Op Add[(Var Local(strlit "tokens_in_access_list")); (panLang.Const(n2w 80)); (Panop Mul[(Var Local(strlit "ns")); (panLang.Const(n2w 128))])])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition YlVZ:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))ns_row.
Lemma YlVa {F}(s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn[eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->exists data i,Ya s(strlit "recs")data/\ Ya s(strlit "i")(n2w i) /\ ordinaryDomain(data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold YlVY;destruct(eval s(panLang.Load One YlVY))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s YlVY=Some(ValWord q)).
{ exact(YlVa _ _ _ L). }
destruct A as(q&Q);pose proof(Ykam s _ _ _(proj2 M)Q L)as D.
unfold YlVY in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite<-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as<-;exact D.
Qed.
Lemma YlVb {F} (s:state 64 F)data i:Ya s(strlit "recs")data ->Ya s(strlit "i")(n2w i) ->eval s YlVY=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold YlVY;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=match eval s YlVY with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data&i&D&I&Dom).
apply YCD in Dom as(_&Limit);change heapEnd with 33806089704 in Limit.
pose proof(YasX(strlit "i")ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[Yvy]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:Ya t(strlit "recs")data).
{ unfold Ya;rewrite(Ybf(strlit "recs")ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(YlVb s _ _ D I),(YlVb t _ _ K Nxt).
replace((i+1)*24+16)with(i*24+16+24)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match Ydp(fun _=>None)ns_row with Some n=>n|None=>0 end.
Lemma YlVc {F}:@Yb7 F YE ns_row row_fee.
Proof. apply(Yeg(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YlVd:N:=YE YlVZ+(YE YlVZ+row_fee)*33806089705.
Lemma YlVe {F}:@Yb7 F YE YlVZ YlVd.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s YlVY)as[[[a]| |]|];lia).
unfold YlVZ in Run,W.
refine(N.le_trans _ _ _(Yn7 YE _ ns_row(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(YlVc(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x YlVY)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YE5 ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YI _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition YlVf(p:prog 64):bool:=match p with While(Cmp asm.Lower _(Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma YlVg:YeM YlVf QG.entry_call=[YlVZ].
Proof. vm_compute;reflexivity. Qed.
Print YlVd.
End Qdk6.
Module Qdk7.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QdX Qs1 QsA Qkk Qbt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Import Qpi QdIj QBF QcJT QdOh.
Definition YlVh:N:=1000+100*Yg9.
Theorem YlVi F:@Yb7 F YE(Yh guestFn_count_tokens_in_data)YlVh.
Proof.
refine(Yhxg[]40 _[strlit "p";strlit "n"]_(specs_nil)_).
intros vs w kx Sh Hx;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?],b as[[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold YlVh,Yg9 in*;try solve[apply Hx;nums].
1:apply(YeY(fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=Ykw(w2n p)0(w2n c) /\a<=100+100*w2n c)); [eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;nums]|].
1:{ intros l w2 a(c&z& -> &Le&Co);pose proof(YkO5(w2n p)(w2n c)(Ykd p)(N.lt_le_incl _ _(Ykd c)));unfold Yg9 in*;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ykd n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=Ykw(w2n p)0(w2n c+1))by(apply Yc5p;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End Qdk7.
Module Qdk8.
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
Import QT QQ QaP QJ QG QaT QkC QbY QaEx Qh5 Qab.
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
Import QG Qe4 Qfy Qbb Qao Qa6 QuX Qab QbZ QaR QfR QT QQ.
Import FrameIterationWork QJ.
Import QdX Qfb Qik Qga Qoe QkI Qgf QdK9 QdJ8 QdJY QdJN QdOh QdOl QcM QdhA QdOm.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdhB QG Qdk3 Qdk6 Qdk7 QdPQ QdPD.
Definition YlVj:=(strlit "count_tokens_in_data",YlVh)::YlVS.
Definition YlVk:=[(YlVf,YlVd)].
Definition YlVl:=YIC YlVk(Yi3 YlVj)(Yh guestFn_calculate_intrinsic_cost).
Definition YlVm:N:=Eval vm_compute in match YlVl with Some v=>v|None=>0 end.
Lemma YlVn:YlVl=Some YlVm.
Proof. vm_cast_no_check(eq_refl(Some YlVm)). Qed.
Definition YlVo:=Eval vm_compute in signing_step((strlit "calculate_intrinsic_cost",YlVm)::YlVj)(strlit "validate_transaction").
Lemma validated:signing_step((strlit "calculate_intrinsic_cost",YlVm)::YlVj)(strlit "validate_transaction")=YlVo.
Proof. vm_cast_no_check(eq_refl YlVo). Qed.
Theorem YlVp {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(Ya0 q x)YlVS ->List.Forall(Ya0 q x)YlVo.
Proof.
intros M R G.
assert(T:List.Forall(Ya0 q x)YlVj).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _<- _.
exact(Ydy _ _ _ _(YlVi F)). }
rewrite<-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YS7 _ _ _ _(YAO _ _ YlVj T)_ _ _ YlVn).
unfold YlVk;constructor;[|constructor].
intros p H;refine(Yku9 _ _ _ _ R _ _ _).
exact(YkuE start _ _ _(proj1 M)YlVg(Ydy _ _ _ _ YlVe)p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 YlVo).
End Qdk8.
Module Qdk9.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qac Qak Qad Qxb Qiz Qaf.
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
Import Qtu Qms QzX Qaw QL1 QSO QuD QbS.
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
Import QG QQ QaM QcO Qak QJ Qab Qaw Qac Qtu Q7K QIg QCd QuD QUJ Qfa.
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
Import Qbs QaP QdB QQ QG QJ Qaf Qae QaT Qau Qas Qab QU Qad Qac ProtectedGlobal Qaw QT QaM Qak QEm QHm Qiz SiteTracker QbL QqP Qxb QlD Qb2t QbY QHn QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QcGH QaX Q4l QbXp Q3b QVe Qb11 QcK QcL Qdk QeT QuH QU6 Q17 Qb2a Qb2X QcE Qb7 QbS QUJ Qfj QdOf QdOg QdOi Q7c Qll QdOj.
Open Scope N_scope.
  Import QdjE QdjG QdjH.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yoi u ->0+1+1<=clock u ->Yn u array ->YlTe u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YwI input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlTf input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,Ykqg m goal YEn Yoi ->spine_slot m(strlit "nal")YZh=true ->m Yoi=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,Ykqg m goal(Yfv "al_keys")YvN ->spine_slot m(strlit "nkeys")YvN=true ->goal<>YvN ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkqC covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yoi u ->Yn u array ->Yhmw u array).
{ intros u array Ru Hp;apply(YkqD 2 start u array);refine(Rows0(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(Ykqh start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:YlTe u)by exact(Decoded(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yoi in P0.
inversion P0;subst;[exfalso;unfold Yoi in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YZh _|-_=>assert(Edge:child_run Yoi u YZh(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yoi;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(YbxG u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yyy _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&Floor&Wide&Field).
exact(YlTg u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(Ykqh start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeW _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_limit).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YekN u t array Cu H Fit Nal Way)|unfold slot_limit;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(YekR u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yyy _ _ _ _ _ _ Path Slot);exact Kc.
+destruct(YbxJ start t YvN M B eq_refl At)as(keys&Pk&Low&High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite<- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _=>refine(YlTc t(set_var(strlit "al_keys")v(set_locals(locals t)mid))keys _ Kc Sm(path_mapped _ _ _ _ M At)Pk Low High _)end.
eapply continuation_run;eauto.
Qed.
  Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqu(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqw(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u Ykqt s ->q<>Ykqt ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 Ykqo Ykqt)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqv(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y92 warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqx as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y92 copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqy as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y92 Ykqo Ykqt)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ykqz as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:YbY QG.entry_call start warm_body row ->YbY QG.entry_call start warm_loop(scan_cost(below(strlit "i")Ykqp)warm_body row(address_limit+1)).
Proof.
apply YkqG;[discriminate|exact(Ykr1)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold Ykqp in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(YceE(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold Ykqp;cbn[eval OPT_MMAP];pose proof(Ykr0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:YbY QG.entry_call start YZX row ->YbY QG.entry_call start copy_loop(scan_cost(below(strlit "i")Ykqq)YZX row address_limit).
Proof.
apply YkqG;[discriminate|exact(Ykr2)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nal")YZX st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykr0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:YbY QG.entry_call start Ykqs row ->YbY QG.entry_call start Ykqt(scan_cost(below(strlit "i")Ykqr)Ykqs row slot_room).
Proof.
apply YkqG;[discriminate|exact(Ykr3)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nkeys")Ykqs st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykr0 x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
End Loops.
End Qdk9.
Module QdkA.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qxb Qiz Qaf.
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
Import Qtu Qms QzX QL1 QaW QSO QuD.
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
Import QG QQ QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QG QJ Qaf QaT Qau Qas Qab QU ProtectedGlobal QT QaM QEm Qc9 QHm Qiz SiteTracker QbL QqP Qxb QlD Qb2t QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 QbP Qhf Qfw QWD QiP Qbe Qr0 QaR.
Import QaX Q4l QVe Qb11 QdOg QdOi QaW QcC Qll QdOj.
Open Scope N_scope.
Import Qdk9 QdPQ QdTx QdIj.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Local(strlit "tx")); (panLang.Const(n2w 256))])); (Panop Mul[(Var Local(strlit "j")); (panLang.Const(n2w 32))])])) (panLang.Const(n2w 1))) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 88)))panLang.Skip) (Assign Local(strlit "j") (Op asm.Add[(Var Local(strlit "j")); (panLang.Const(n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition YlVq:=While(below(strlit "j")nb_exp)blob_row.
Definition YlVr(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(If _(panLang.Raise _ _)_)_)=>bool_decide(n=strlit "nb")|_=>false end.
Definition YlVs:=Eval vm_compute in List.hd panLang.Skip(YeM(heads YlVr)QG.entry_call).
Definition YlVt:=Dec(strlit "j")One(panLang.Const(n2w 0))YlVs.
Definition YlVu(p:prog 64):bool:=match p with Dec _ _ _ a=>heads YlVr a|_=>false end.
Definition YlVv:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 6))nb_exp) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 87)))panLang.Skip.
Definition YlVw:=Seq YlVv YlVt.
Lemma YlVx: (forallb(Yrn YlVr Ymt)(functions guestAst)=true/\YeM(Yjw YlVr)QG.entry_call=[YlVs;YlVq]) /\ YqC(heads YlVr)YlVt/\YlVr YlVq=true/\YeM YlVr QG.entry_call=[YlVq] /\YqC YlVu YlVw.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(YlVv,x)=(None,y) ->exists n,Ya y(strlit "nb")n/\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y(fun m Z=>False_rect _(raise_ends _ _ _ _ Z))E)as(-> &w&G&H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _(H N))).
subst w;unfold nb_exp in G;cbn[eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(YkO9(n2w 6)n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma YlVy q u s:reached QG.entry_call start q u ->child_run q u YlVq s ->q<>YlVq ->Ya s(strlit "j") (n2w 0) /\exists n,Ya s(strlit "nb")n/\w2n n<=6.
Proof.
intros Ru Edge No.
destruct YlVx as((D&Only) &Par&Hit&_&Guard).
pose proof(Ykqm YlVr u s q _ D(YJ _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YlVs in Edge;inversion Edge;subst;reflexivity).
destruct(YkT _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
destruct(YkT _ _ _ _ _ Guard(proj1 M)Rx eq_refl)as(y&Ry&Body).
assert(L:exists n,Ya x(strlit "nb")n/\ w2n n<=6).
{ unfold YlVw in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n&B&Bound).
unfold YlVt in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;split;[apply YaT|].
exists n;split;[apply Yat;[discriminate|exact B]|exact Bound].
Qed.
Theorem YlVz row:YbY QG.entry_call start blob_row row ->YbY QG.entry_call start YlVq(scan_cost(below(strlit "j")nb_exp)blob_row row 6).
Proof.
change YlVq with(While(below(strlit "j")nb_exp)blob_row).
apply YkqG;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nb")blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YlVy q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End QdkA.
Module QdkB.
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
Import QT QQ QaP QJ QG QaT QbI QkC QbY QaEx Qh5 Qbt Qap Qab.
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
Import QG Qe4 Qfy Qbb Qao Qa6 QuX Qab QbZ QaR QfR Qbt Qap QT QQ.
Import FrameIterationWork QJ.
Import QdX Qfb Qik Qga Qoe QkI Qgf Qbf QdK9 QdJ8 QdJY QdJN QdOh QdOl QcM QdhA QdOm.
Open Scope N_scope. Open Scope hol_string_scope.
Import QG Qdk6 QdPQ QdPD QdkA Qdk8 Qbt Qap Qbf Qll.
Definition row_fee:=Eval vm_compute in match Ydp(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Yb7 F YE blob_row row_fee.
Proof. apply(Yeg(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(YlVr,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Definition check_quote:=YIC check_marks(Yi3 YlVo)(Yh guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::YlVo.
Theorem check_ok {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(Ya0 q x)YlVo ->List.Forall(Ya0 q x)check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YS7 _ _ _ _(YAO _ _ YlVo G)_ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(Yku9 _ _ _ _ R _ _ _).
destruct YlVx as(_&_&_&Only&_).
exact(YkuE start _ _ _(proj1 M)Only(YlVz start M _(Ydy _ _ _ _ row_work))p H).
Qed.
Print check_price.
End QdkB.
Module QdkC.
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
Import QgV Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork.
Import QBS.
Import QiX QdX QC2 Qga QcM.
Import words.
Import QDf Qrk QdM8 Qik QdJH QdMC.
  Import QdaC QdaE QdaF QnZ Qoe QdJS QaM Qa69 Qbo Qa6Y.
Definition fee_rate:N:=2000000000000.
Definition pair_plan:=QdaF.take_cost trial_text(YDl,YEs) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdaF.cost_good F trial_text(trial_text_ok F)).
split;[exact YNo|exact YOl].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YDl YEs 400(before_mark charge_cut blue_pair) [].
Import QdaN.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbt.Yb7 F YE(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YDl YEs 400(before_mark charge_cut blue_pair) []2329 s YNo YOl front_ok M(knows_none F s)r t k).
Qed.
Import QiX QdPi.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yd8 fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YNo|exact YOl]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(Y4X fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yd8 fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(QiX.at_seq _ _ _ _ _ _ _ _).
+exact(Y4X fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdkC.
Module QdkD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaM.
Import extra.
Import Qa3W Qa2Y Qj4 Qa6.
Import lemmas.
Import Qa6 QaA.
Import alignment.
Import Qrl Qbb Qa5B Qa2j.
Import QaM QJ Qam QN.
Import Qa6m QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbZ QT QN QQ QJ QS4 QaM Qa2j Qa5o Qa5B QU Qa5n Qn8.
Import Qc2 Qao Qmk QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaA QaM QfD Qa1 QJ Qn8 Qc2 Qac Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdkC QdaE QdaS QdaD Qfb QdX QdaR.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YQJ entry(YfH(strlit "ev")64)_ v(YdJ entry _ ev 64 V)Loaded)as DM;pose proof(Ye4 entry ev 64 gas V DM G)as Gas;destruct(YX2 entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5k _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YQJ s(YfH(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye4 s ev 112 msg Ev DM Msg)as M.
pose proof(YTF _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5k _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YQJ st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybg st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybg st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YTF _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJf _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb5Y _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdaS.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJf _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YTF _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YMS _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yl in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Ydr x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdkD.
Module QdkE.
Import Qac.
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
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ Qc6 QBk QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork.
Import QBS.
Import QiX QdX QC2 Qga QcM.
Import words.
Import QDf Qrk Qik QdJH Qa6p.
  Import QdaC QdaE Qoe QS4 QaM Qbo Qa6Y QdkD QdkC QdaD QbZ Qaz.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yd8 fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3w _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(Yz9 fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaB YE charge_tail u)as(j&J).
destruct(Yaoc _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YMS _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qc6.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdkE.
Module QdkF.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qkw Qmi Qfb FrameIterationWork.
Import QBS.
Import QiX Qlx QdX QC2 Qga QcM.
Import words.
Import QDf Qrk QdM8 QdJS Qik QdJH Qa6g Qa6p QdaB QdMC.
  Import QdkE QdaE QdkC QdaK.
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
Definition base_rows:rows_fun:=known(YbW Ye6)sharp_rows.
Definition curves:rows_fun:=known YDl YEs.
Definition digits:rows_fun:=least base_rows(known(fst YYi) (snd YYi)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(Y4X lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n) ->Ycf lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycf lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Lemma check_ecrecover:YdY(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YdY(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YdY(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlJI)(snd YlJI)).
Lemma check_p256:YdY(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Definition modexp_paid:N:=Eval vm_compute in match grown digits(Yh guestFn_pre_modexp)with Some n=>n|None=>0 end.
Print modexp_paid.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbP:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbP:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_modexp:YdY(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.
Lemma new_computed:YdY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya0 root start)Ye6.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yh9 root start Ye6 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YDl YEs YNo YOl)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YYi).
{ exact(YlIq F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QdcK.YlLQ root start/\ forall s,reached root start blue_pair s->mapped s->QdaD.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Ycf lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Yel _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Yel _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Yel _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(Yel _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlJJ F))(proj2(YlJJ F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QGF.YGi QdcI.fee_rate lean_rate s(QdcF.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdcJ.YlLP true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QGF.YGi QdcI.fee_rate lean_rate s(QdcF.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdcJ.YlLP false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Yel _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycf lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ybv lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start Yl1 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ybv lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (Yel _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yz9 lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdkF.
Module QdkG.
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
Import QkI Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QtB QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Lemma pre_entry {F} root(start:state 64 F)n:Ybv lean_rate root start run_body n ->Ycf lean_rate root start(Yd2 n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QxI.run_decl)). subst body.
exact(P s R M H).
Qed.
End QdkG.
Module Q5C.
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
Import QcK QcL Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB Qyd QBu QBd Qx0 QBh QBt QfH QyQ QdYF QdYD.
Definition ws_prices:=paid_table(over YkeX)funded_prices YkeZ.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>Ycq witness_rate QG.entry_call(set_clock k s0) (Ybp ws_layers)).
Proof.
refine(Ybk _ _ _(Yad _ _ YkeY funded_environment)).
intros input ctxt s0 k(E&R).
exact(YkVy witness_rate _ _ _ YkeZ E _ _ R ws_checked).
Qed.
Import QcM Qfb FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJj QdIl.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over YkeX)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>Ycq witness_rate QG.entry_call(set_clock k s0) (Ybp hot_layers)).
Proof.
refine(Ybk _ _ _(Yad _ _ YkeY ws_environment)).
intros input ctxt s0 k(E&R).
refine(YkVy witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply YzH;[exact R|].
intros ps p sh L;rewrite QdIl.alloc_lookup in L;injection L as _<- _;apply QdJj.alloc_paid.
Qed.
Definition sstore:=Eval vm_compute in match Ybp hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ybp hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Print sstore. Print sload.
Lemma hot_prices_checked:Ybp hot_layers(strlit "op_sstore")=Some sstore/\ Ybp hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import QiX.
Definition hot_rows:list YbP:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
End Q5C.
Module QdkH.
Import Qse QoM QlH QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa4 QaR QaH QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3.
Import Qqn QpH QcO QfY Qq3 Qou Qhn Qbq QT QnY QoI Qo1 Qrz Qjw Qig.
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
Import Qao.
Import SiteTracker.
Import Qbz QdL Qcu QaX Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import QT QiS Qjf Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr QJ Qab Qnw QpO QN QgU QG.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs.
Import panSem.
Import QuA Qtf Qfa Qmx QcF Qlm QcK QcL.
Import FrameIterationWork.
Import QvD QwK.
Open Scope N_scope.
Import QwF Qh6.
Import Qem Qa3 SiteTracker QBw QSZ IRBackCapBuilderShift.
Import QdaC QdaX QdaY Qdae Qdah Qdam.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->QdkF.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ QdcK.YlLR Qdb0.done_pairs_hold)QdNf.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End QdkH.
Module QdkI.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qa6 QuX QbZ QcR Qab.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL QDf Qvf QFd Qtg QMr QMo Qtk QMs QMt QdkF.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv QdYD.witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdYD.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq QdYD.witness_rate root start(QfH.Ybp Q5C.hot_layers) ->List.Forall(Ycf lean_rate root start)Q5C.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Q5C.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Q5C.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdkG QGs QtB.
Definition split_rows price m:=YeL lean_rate(known m sharp_rows)Yez 200 YCW(Q5C.hot_rows++Ykkm lean_rate m[Yd2 price]).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YvU root start f args out) ->List.Forall(Ycf lean_rate root start)R ->YwB lean_rate m R split_all=Some n ->Ybv lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Ykib s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YC2(YGS lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YGS in Q.
destruct(walk_ok lean_rate _ Yez R root start A(YiU root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=YbW Ykz in YwB lean_rate m(split_rows price m)split_all.
  Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaN(YbW Ykz)) [(dispatch_name,done_flat)]YeC with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaN(YbW Ykz)) [(dispatch_name,done_flat)]YeC=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Ycf lean_rate root start(Yd2 price) -> (let m:=YbW gs in YwB lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(Ya0 root start)gs ->Ycq QdYD.witness_rate root start(QfH.Ybp Q5C.hot_layers) ->Ybv lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Yh9 _ _ _ G)_ Check).
unfold split_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Ykkm;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YIt[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yez(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbW lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YdY(exit_cost(YbW lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yez.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)lower_given ->Ybv lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yez _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNf.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 lean_rate s YR price).
Theorem finished_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Given QdkH.done_pairs_hold) (Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ Q5C.hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq QdYD.witness_rate YR s(QfH.Ybp Q5C.hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycq lean_rate YR s(QfH.Ybp[(dispatch_name,done_flat)])).
{ apply YzH.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YSG in D;injection D as _<- _;exact(marked_dispatch _ _ Ykz pre_new done_flat(QdkG.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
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
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+(28+revert_exit_flat))eq_refl _).
refine(YRG _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdkI.
Module QdkJ.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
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
Import Qbb QT Qao QN QQ Qa6 QuX QbZ QcR Qab.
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
Import QG QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcK QcL Qgf QaR QbZ.
Import QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL Qvf QFd Qtg QMr QMo Qtk QIb QMs QMt QdkF.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv QdYD.witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdYD.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq QdYD.witness_rate root start(QfH.Ybp Q5C.hot_layers) ->List.Forall(Ycf lean_rate root start)Q5C.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Q5C.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Q5C.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdkG QtB QdkI QBO QB2.
Definition restore_given:=List.app QBO.new_given[(strlit "state_restore",YIj)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbW lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YdY(exit_cost(YbW lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yez.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)lower_given ->Ybv lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yez _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNf.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 lean_rate s YR price).
Theorem finished_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Given QdkH.done_pairs_hold) (Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ Q5C.hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq QdYD.witness_rate YR s(QfH.Ybp Q5C.hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycq lean_rate YR s(QfH.Ybp[(dispatch_name,done_flat)])).
{ apply YzH.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YSG in D;injection D as _<- _;exact(marked_dispatch _ _ Ykz pre_new done_flat(QdkG.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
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
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(YRG _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdkJ.
Module QdkK.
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
Import QGs QIH Qtk QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk.
  Import QMY.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykek trie_given(YDW trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaN leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaN leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app Ykz[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Definition fast_extras:=[(strlit "ws_account_leaf",QdYQ.leaf_steps);(strlit "decode_account_from_leaf",Qdiv.leaf_cost)].
Lemma fast_rows {F} root(start:state 64 F):List.Forall(Ya0 root start)fast_extras.
Proof.
unfold fast_extras;constructor.
- refine(Qkw.YdM root start "ws_account_leaf" _ _ _(Ydy _ _ _ _(QdYQ.Y5W F)));vm_compute;reflexivity.
- constructor;[|constructor].
refine(Qkw.YdM root start "decode_account_from_leaf" _ _ _(Ydy _ _ _ _(@Qdiv.account_price F)));vm_compute;reflexivity.
Qed.
Definition fast_price:=Eval vm_compute in match grow lean_rate(known(YbW fast_extras)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Print fast_price.
Lemma fast_checked:grow lean_rate(known(YbW fast_extras)sharp_rows)Yez 100%nat[] (Yh guestFn_ws_get_account_optional)=Some fast_price.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=YeL lean_rate(known(YbW extras)sharp_rows)Yez 200 names[(strlit "ws_get_account_optional",([top],fast_price));Yd2 pre_new].
End QdkK.
Module QdkL.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6.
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
Import Qbb QT Qao QN QQ Qa6 QuX QbZ QcR Qab.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import QcL Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork Qbf.
Import QBS QiX Qlx QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL QDf Qvf QFd Qtg QMr QMo Qtk QMs QMt QdkF.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv QdYD.witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdYD.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq QdYD.witness_rate root start(QfH.Ybp Q5C.hot_layers) ->List.Forall(Ycf lean_rate root start)Q5C.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Q5C.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Q5C.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YCW(Q5C.hot_rows++Y2B lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YvU root start f args out) ->List.Forall(Ycf lean_rate root start)R ->YwB lean_rate m R split_all=Some n ->Ybv lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Ykib s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YC2(YGS lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YGS in Q.
destruct(walk_ok lean_rate _ Yez R root start A(YiU root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=YbW Ykz in YwB lean_rate m(split_rows m)split_all.
  Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=YbW gs in YwB lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya0 root start)gs ->Ycq QdYD.witness_rate root start(QfH.Ybp Q5C.hot_layers) ->Ybv lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yh9 _ _ _ G)_ Check).
unfold split_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkfQ _ _ _ _ G)].
Qed.
Definition exit_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YIt[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yez(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbW lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YdY(exit_cost(YbW lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yez.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)lower_given ->Ybv lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yez _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaN(YbW Ykz)) [(dispatch_name,mark_flat)]YeC=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->Yx9 lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _ Given(Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ Q5C.hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq QdYD.witness_rate YR s(QfH.Ybp Q5C.hot_layers)).
{ intros f ps body rt n D Q;exact(YhI _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycq lean_rate YR s(QfH.Ybp[(dispatch_name,mark_flat)])).
{ apply YzH.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YSG in D;injection D as _<- _;exact(marked_dispatch _ _ Ykz mark_flat mark_checked Gm B). }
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
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YeC Ybo) (1+(mark_select+5))eq_refl _).
refine(YRG _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdkL.
Module QdkM.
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
Import QG QgV QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK Qgf QaR QbZ.
Import Qc6 QJ.
Import QkI Qfb FrameIterationWork.
Import QiX QcM.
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
Import Qbb QT Qao QQ Qa6 QuX QbZ Qab.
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
Import QG QgV QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK Qgf QaR QbZ.
Import Qc6 QJ.
Import QkI Qfb FrameIterationWork.
Import QiX QcM Qga QdkF.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Import Qcp Qc6.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbH s t j ->j+rate*room t<=price+rate*room s).
End QdkM.
Module QdkN.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab.
Import QjJ SiteTracker.
Import Basic.
Import Qak Qe4 Qfy.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw Qgx Qjl QT Qkt Qex Qa4 QaP QAU Qos QQ QdL QHs QBb Qgk Qzt Qem.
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
Import QG QgV Qfa QcO QY QN QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf QcK QcL Qdk QeT Qa3 Qdu Qc6 QcM QfH Qua QtU.
Import QtU.
Open Scope N_scope.
Import ListNotations.
Import QoG Qj6 QJc QNI Qfa Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLM QfH QMR QdUF QdUO QdkM QdUJ QdUQ QN8.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)rate cheap) ->Yx9 rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 rate s YR high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->Ybv rate Yaf sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal Yx3(Yx3+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd(Yad _ _ Split(Yad _ _ Med Cl)))(Yad _ _(Yad _ _(Yad _ _ Dear Done)Yl2Z) (Yad _ _ Ycw(Ykfs _ 3(Yad _ _ Ycw YeF)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold YeT in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykfr input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YWI cheap dear terminal rate _ _(YhI rate _ _ Yaf sys YR terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdUQ.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(reached_trans _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(reached_trans _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(Yl5j s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YFr _ _ _ P L)_)));lia.
Qed.
End QdkN.
Module QdkO.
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
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdkO.
Module QdkP.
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
Import QdkO QdUO.
Theorem quick_given quick_price(checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YjS Ye6 ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybk _ _ _(Yad _ _ G(Yad _ _ YvO QdkH.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya0 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykkn YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price Gm _(Yel _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ymm;[exact(Yh9 _ _ _ Gm)|apply YiU|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdkP.
Module QdkQ.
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
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QiX QdX Qga QcM.
Import words.
Import QGs QIH QdkF.
Local Opaque evaluate Yi guestAst evaluate_decls YhZ YbW walk.
Import Qrk QdkK.
Definition quick_price:N:=Eval vm_compute in match YhZ account_rates lean_rate extras[84;85;240;245]paid_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdkQ.
Module QdkR.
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
Import QGs QIH QoG QcK QcL QtB QdNf Quf QdkF.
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
Theorem quick_given quick_price(checked:YdY(YhZ account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true):YjS Ye6 ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybk _ _ _(Yad _ _ G(Yad _ _ YvO QdkH.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya0 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdM _ _ "calculate_blob_gas_price" _ _ _(Ydy _ _ _ _(QdUd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykkn YR s account_rates lean_rate extras[84;85;240;245]paid_ranges quick_price Gm _(Yel _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ymm;[exact(Yh9 _ _ _ Gm)|apply YiU|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdkR.
Module QdkS.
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
Import QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QxM QJ.
Import QkI Qmi Qfb FrameIterationWork Qbf QbR.
Import QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT QN Qaz Qa6 QuX QbZ.
Import QdX Qga QcM QIH QdkF Qrk Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import QbR Qe4 Qfy QbQ.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QAU QdL QHs QBb QBE Qgk Qzt Qem.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qfa QcO QN QaH Qbf Qaz.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qdu QcM Qmi.
Import QJc Qfa QOH QdkF.
Import QO4 Qvr Qn1 QmW Qik Qoe QnZ.
Import QPY.
Import Base.
Import list.
Import QN QT Qbf QbQ QdX Qfb QxI Qik Qga QnZ Qoe QmW Qlx Qn1 QbR Qpi QsA QrO.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QaR Qe7 Qaz QbZ QbR QT QN QdX Qbf QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition quick_low:YoJ:=YoV|+(strlit"u256_divmod",Yl4v)|+(strlit"u256_div",Yl4x)|+(strlit"u256_mod",Yl51)|+(strlit"u256_mulmod",YOS)|+(strlit"u256_addmod",YOS)|+(strlit"fn_mul",Yl57)|+(strlit"trie_lookup",QMY.trie_lookup_price).
Lemma quick_low_env F:@Yds F(YaN quick_low).
Proof.
unfold quick_low.
refine(YwX _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(QMY.trie_lookup_work F)]].
refine(YwX _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl58 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Yl56 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Yl55 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl52 F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl4y F)]].
refine(YwX _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl4w F)]].
exact(@YGd F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(YkWM trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply YkWO;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YP8 F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known YbW all_loops Yl5F.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(YbW P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in Yl5F(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(Ya0 root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Yh9 root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YBe root start op_loops.
Proof.
exact(YkVE root start _(Yl5G F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End QdkS.
Module QdkT.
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
Import Qc6 QdX Qga QcM QIH QoG QdNf QdkF Qrk Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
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
Theorem grow_alive root(start:state 64 F):Yby lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(Ydr m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End QdkT.
Module QdkU.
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
Import QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QxM QJ Qyd QfH.
Import QkI Qkw Qmi Qfb FrameIterationWork.
Import QBS QiX Qlx QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN Qaz Qa6 QuX Qbd QbZ Qab.
Import QuG QLX Qvc Qvf QtK QMo QMt.
Import QdkI QBO QdkJ QdX QC2 Qga QcM QcR QDf QGs QIH QdkF Qrk QdkK.
Import QMY.
Import panSem.
Import panProps.
Import QT QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 Qaz QbZ QT QN QdX Qfb Qpu QJB QHI Qik QJh Qga QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QAU QdL QHs QBb QBE Qgk Qzt Qem QEl.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qic Qfa QcO QkT QN QaH Qaz.
Import QJ Qbd FrameIterationWork.
Import QaR QzC Qgf Qa3 QkI Qkw Qdu QcM QfH Qmi.
Import QtK QG8 QJc Qfa QuG QfH Qvc Qvf QOH QPF QdkF QdkL QdkI QdkP QdkJ.
Import QdkK QdkI QO4 Qvr Qik Qoe.
Import Base.
Import QN QT QdX Qfb Qik Qga Qoe Qlx Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match QfH.Ybp Q5C.hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YdY(grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbP:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:YbP:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=YeL lean_rate T X 200 late_names(ws_row::YeL lean_rate T X 200 tab_names[Yd2 pre_new;decode_row]).
Definition op_base T X P:=Ygn lean_rate T X P 200 late_names(ws_row::Ygn lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=Ygn lean_rate T X P 200 YL3(op_base T X P).
Definition op_high T X P:=Ygn lean_rate T X P 200 YCW(op_mid T X P).
Definition op_exit T X P:=Ygn lean_rate T X P 200 YIt(op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_mid T X P))paid_ranges.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:YdY mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_high T X P))split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.
Definition op_select R:=awalk lean_rate(op_rows extras)op_loops[]R 200[]YeC.
Definition select_flat_of:=match op_select[(dispatch_name,([top],high_flat))]with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.
Definition exit_given:=List.app extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid(op_rows extras)X in awalk lean_rate T X P(op_exit T X P)200[]Ybo.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.
Lemma exit_checked:YdY exit_quote exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbW walk awalk op_rows op_loops YeL Ygn grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya0 root start)extras.
Hypothesis Pre:Ycf lean_rate root start(Yd2 pre_new).
Hypothesis Hot:Ycq QdYD.witness_rate root start(QfH.Ybp Q5C.hot_layers).
Lemma decode_holds:Ycf lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QfH.Ybp Q5C.hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QcM.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(QdkI.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:Ycf lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start)100%nat _[]_ s(Yel _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma paid_hold:List.Forall(Ycf lean_rate root start) (op_paid(op_rows extras)op_loops).
Proof.
unfold op_paid;apply Ymm;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply Ymm;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall(Ya0 root start)P ->List.Forall(Yby lean_rate root start) (op_base(op_rows P)op_loops(op_paid(op_rows extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply YOv;[exact T|apply op_loops_hold|exact Q|constructor;[exact(YFF _ _ _ _ ws_holds)|]].
apply YOv;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YFF _ _ _)Q).
Qed.
Lemma mid_hold:List.Forall(Yby lean_rate root start) (op_mid(op_rows extras)op_loops(op_paid(op_rows extras)op_loops)).
Proof. unfold op_mid;apply YOv;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.
End Alive.
End QdkU.
Module QdkV.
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
Import QgV QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QJ.
Import Qfb FrameIterationWork.
Import QiX QcM.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qa6 QuX QbZ Qab.
Import QdX Qga QcM QIH QdkF Qrk.
Import QMY.
Import panSem.
Import panProps.
Import QT QbZ.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import QcM QDw.
Import List.
Import words alignment.
Import QaR Qe7 QbZ QT QdX Qfb Qpu QJB QHI Qik QJh Qga QcM Qw3 QJ.
Import alist.
Import QiX.
Import Qrk Qkz Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QdL QHs QBb QBE Qgk Qem.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QgV Qfa QcO QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf Qa3 Qdu QcM.
Import QJc Qfa QOH QdkF.
Import QO4 Qvr Qik Qoe.
Import Base.
Import QT QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr Qkz Qnf QdkS.
Import QdkT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdkU QdOj.
Definition YlW0:=Ygn lean_rate(op_rows[])op_loops[]200 tab_names[(strlit "htab_grow",([top],0))].
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Local Opaque YlW0.
End Price.
End QdkV.
Module QdkW.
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
End QdkW.
Module QdkX.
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
Import Qlu Qau Qa8 QaP QaM QJ Qab Qxb Qiz.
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
Import QN QaM Qp9 QcO QJ Qab QV6 Qt9 QOY Qic Qtu QfQ Q7K Q45 QIg QCd QuD Qlu QpM QkT Qd3i Qd3h Qd3Z QSY QUJ QdC7 Qfa.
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
Import Qbs QFk QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM QEm Q8I Q8J QHm Qiz Qp9 Q0I Q7u Qb2o Qb2y Q5r SiteTracker QbL Qb2z Qb30 Qb33 QXx QcF1 Q8N QqP Qxb QAF Qlu QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QcGb QcG4 QpM QcG1 QcG3 QavN Qava Qa8 Qhx Qc7 Qhf Qfw QcEt QbXX QcGL QcHn QcEx QcFb QWD QiP QcGA Qr0 Qap QaR.
Import QaX Q4l QVe Qb11 Qic QUJ QdOe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QfH QdPD Qgf QbY QdPQ QdSU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Deep.
  Variables(mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some(price p)else if has_loop p then match p with|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b)) |If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YE p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YE p)) (deep_quote b) |DecCall key sh f args b=>plus(Some(YE p)) (plus(match YkVQ prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b)) |_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNS:forall p n,plain p=Some n ->YbY root start p n.
Hypothesis YIK:YhX root start prices.
Hypothesis rate_ok:Ycq C root start rate.
Hypothesis Yl9c:forall p,mark p=true ->Ybv C root start p(price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->Ybv C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as<-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as<-;reflexivity);exact(Yl9c p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start YNS YIK rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply YgJ in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkVP C _ _ _ _ _ _ _ _ _(YZr C prices rate root start YIK rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qw3.YkVT C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(YIK _ _ _ _ _ D Qa).
Qed.
End Deep.
End QdkX.
Module QdkY.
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
Import QT QN QJ QbY QQ Qc7 Qak QY QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM Qak QG QT QN QJ QQ QbV Qoz QTO QaP QcE Qhl Qeg Qcz Qhx Qj7 Qad Qae QY QBa QaH Qab Qah Qaw Qao Qfv.
Import finite_map alist.
Import QT Qq7 QQ QJ QN Qau QG Qae.
Import HostMemory.
Import QaP Qcz Qab QbV Qad Qxb Qiz QzM QaM QQ QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QYF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QaQ Qa0 QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi QMQ Qa8 Qae QaL QuH QXI QdPl Qc6 Qev.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qak Qe4 QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI QMQ QaL Qad QdPp QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl QdJ QdTa QdPq QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yao b tx 16 acc/\Yao b acc 24 c/\w2n c<=2097152/\ room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(YdT c sys)(YdT c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yn sys h ->w2n h<=w2n tx) ->Yb8 b tx ->Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAv _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yao b tx 16(Yq r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yq r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,Yo8,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkNA start lower ->forall sys inc(b:S),reached QG.entry_call start Yaf sys ->reached Yaf sys Yba inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YJX start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(Y0b out start sys o inc b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected(YjXZ out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys Yba inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->accounts_taken sys b).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 1 _ Ycw)(Yl6 1 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+1)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(YkNC input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(YdT 1 sys)(YdT 1 inc)(YdT 1 b) (Yi4 1 _ _ _ _ Root) (Yi4 1 _ _ _ _ Route) (Yi4 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QdkY.
Module QdkZ.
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
Import QU QT Qap QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ Qe7 Qap Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM QaL Qfy QB8 QXC QcM Qac QdPi QdKh QdPn.
Import HostMemory.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qab QcK QcL Qdk Qxp.
Import IRPreSettled QdjB.
Import QGF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition counted_price m tail:N:=YE YjD+(YE YTR+(YE YOb+(YE Y9w+ (1+((YE account_loop+(YE account_loop+account_row_price)*m)+tail))))).
Local Opaque Ycz YbB source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yao s tx 16 acc ->Yao s acc 24 m -> (forall z,reached YjD s YbB z ->mapped z ->has_heap z ->Yd8 C z YbB tail) ->Yd8 C s YjD(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YjD s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YE YjD)with(YE(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTR))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTR in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkwL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yao z acc 24 m)by exact Cell.
replace(YE YOb)with(YE(Dec(strlit "cap")One(Ye5y(strlit "aw"))Y9w))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YKc z _ acc m c Az Cz Vc)as ->.
rewrite YkwK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YZk C u _ _ _(count_rounds C YjD s u(strlit "i")(strlit "cap")Ycz account_row_price m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (YrG C _ _ _ _ YkwJ(Ydy _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbB)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition YlW1:N:=Eval vm_compute in counted_price 0 scan_base.
Definition YlW2:N:=Eval vm_compute in scan_byte+(YE account_loop+account_row_price)/120+1.
Eval vm_compute in(YlW1,YlW2,scan_byte).
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
  End Facts.
End QdkZ.
Module Qdka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qak Qfy QXC Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn Qc6 QcM.
Import Lia.
Import QdWq Qac Qev QfH Qad.
Theorem YlW3 {F} (s z t:state 64 F)r:mapped s ->reached Yaf s YjD z ->evaluate(Yaf,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YjD=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yo8;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yaf s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 YlB5)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YAN tail_mark Yti(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlB6 _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(Yew _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End Qdka.
Module Qdkb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qak Qfy QXC Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPn Qc6 QcM.
Import Lia.
Import QdWq QuH Qdka.
Lemma YlW4 {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok Yaf=true -> (forall d,(forall z,reached Yaf(YdT 1 s)YbB z ->room s<=room z+d) -> (forall z,reached Yaf(YdT 1 s)YjD z ->room s<=room z+d) ->Yd8 rate s Yaf(price+byte*d)) ->Yd8(rate+byte)s Yaf price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(Yew _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yaf(YdT 1 s)YbB z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlB7(YdT 1 s)z(YdT 1 t)r M R(YZ6 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached Yaf(YdT 1 s)YjD z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlW3(YdT 1 s)z(YdT 1 t)r M R(YZ6 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End Qdkb.
Module Qdkc.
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
Import QT QN QbZ.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPn.
Import HostMemory.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qab QcK QcL Qdk Qxp.
Import IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
  End Facts.
End Qdkc.
Module Qdkd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiD Qasa QJ QY.
Import finite_map alist.
Import Ast.
Import QN QT QJ Qaf Qav.
Import asm.
Import Qfy QiD QaX Qab Qav QN QT Qaf QJ QY QG.
Import Base.
Import panSem panProps.
Import Qeg QT.
Import Qkn Qfy Q3w QayO Qaf Qab QN QG QaW QiD Qay8 QUS QY QJ Qav QeX QdIZ QdIc.
Import List.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YlW5(p:prog 64):bool:=match p with|Dec k _ _(Seq _(Seq _(Seq _ _)))=>bool_decide(k=strlit "kb") |DecCall k _ f _(Dec _ _ _(DecCall _ _ g _ _))=>(bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(g=strlit "htab_get"))%bool|DecCall k _ f(Var Global g::_)(Seq _(Dec _ _ _ _))=>(bool_decide(k=strlit "m") &&bool_decide(f=strlit "htab_get") &&bool_decide(g=strlit "bal_accounts"))%bool|_=>false end.
Definition Yxt:=[Yh guestFn_idx_start_storage;Yh guestFn_add_storage_write;Yh guestFn_remove_storage_write].
Definition YlW6:=List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";
"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";
"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx";
"idx_start_storage";"add_storage_write";"remove_storage_write"].
Definition quiet f:=negb(List.existsb(fun k=>bool_decide(f=k))YlW6).
Definition YlW7(mark:prog 64->bool)closure(p:prog 64):bool:=match p with Dec _ _ _ b=>excludes_site mark closure b|DecCall _ _ f _ b=>(closure f&&excludes_site mark closure b)%bool|_=>false end.
Definition item_mark(p:prog 64):bool:=match p with DecCall _ _ _ _(Seq(If _(DecCall _ _ g _ _)_)_)=>bool_decide(g=strlit "idx_start_storage")|_=>false end.
Definition nothing(f:mlstring):=false.
Example entry_marks: (forallb(YaF YlW5 quiet)(functions guestAst)=true/\forallb(YlW7 YlW5 quiet)Yxt=true) /\ (item_mark Yhj=true/\YlW7 item_mark YSv Yhj=true/\forallb(YaF item_mark YSv)(functions guestAst)=true/\ forallb(YaF item_mark nothing)(functions guestAst)=true) /\ (checked_frame_control YeMm(YuJ YeLr)YbB=true/\checked_frame_control item_mark nothing YgE=true/\ forallb(fun q=>(YlW5 q&&negb(checked_frame_control YeMm(YuJ YeLr)q) &&negb(checked_frame_control item_mark nothing q))%bool)Yxt=true/\ checked_frame_control(fun _=>false)YeLs Yhj=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_items:YeM item_mark YgE=[Yhj;Yhj].
Proof. vm_compute;reflexivity. Qed.
  Lemma YlW8 {F}mark closure p(s:state 64 F)q u:forallb(YaF mark closure)(functions guestAst)=true ->code s=Yi ->YlW7 mark closure p=true ->child_run p s q u ->excludes_site mark closure q=true.
Proof.
intros T C In Step;destruct p;try discriminate In;cbn[YlW7]in In;inversion Step;subst;try exact In.
all:apply andb_true_iff in In as(Cf&Cb);try exact Cb.
all:eapply YeP;[exact T|exact C|eassumption|exact Cf].
Qed.
  Section Routed.
Context {F:Type}(mark bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F).
Hypothesis Table:forallb(YaF bad closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Lemma routed target s:checked_frame_control mark allow root=true ->reached root start target s ->bad target=true ->checked_frame_control mark allow target=false ->exists p u,mark p=true/\reached root start p u/\reached p u target s.
Proof.
intros Checked Reach Bad Out.
assert(Path:(exists p u,mark p=true/\reached root start p u/\reached p u target s) \/excludes_site bad closure target=true \/checked_frame_control mark allow target=true).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;exact Checked|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[(m&u&Mk&Rm&In)|[Closed|Check]];[left;exists m,u;split;[exact Mk|split;[exact Rm|exact(reached_child _ _ _ _ _ _ In Step)]]|right;left;exact(YAN _ _ Table _ _ _ _ C Step Closed)|].
destruct(mark p)eqn:Mk;[left;exists p,x;split;[exact Mk|split;[exact Visit|exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)]]|].
right;destruct Step;cbn[checked_frame_control]in Check;rewrite Mk in Check;repeat rewrite andb_true_iff in Check.
all:try solve[right;tauto].
all:try solve[right;destruct(negb _);tauto].
all:try solve[right;cbn[checked_frame_control];rewrite Mk;exact Check].
all:try solve[left;eapply YeP;[exact Table|exact C|eassumption|apply Subs;first[tauto|destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check]]].
all:destruct dst as[[kind k]|];try destruct kind;discriminate Check. }
destruct Path as[X|[Ex|Ck]];[exact X| |congruence].
pose proof(YaU _ _ Table target s target s(YJ _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Routed.
  Section Entered.
Context {F:Type}(lower:N)(bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Table:forallb(YaF bad closure)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:YkNk lower root start P allow.
Hypothesis Bodies:forall f(s:state 64 F)args b ls rt,code s=Yi ->allow f=true ->QJ.entry_call s f args b ls rt ->excludes_site bad closure b=true \/YlW7 bad closure b=true.
Lemma YlW9 target s:checked_frame_control(fun _=>false)allow root=true ->P(Yj start) ->reached root start target s ->bad target=true ->checked_frame_control(fun _=>false)allow target=false ->lower<=clock s ->P(Yj s).
Proof.
intros Checked Initial Reach Bad Out.
pose proof(checked_timed_frame lower root start P Code(fun _=>false)allow Calls ltac:(intros p X;discriminate X))as Normal.
assert(Path:excludes_site bad closure target=true \/(YlW7 bad closure target=true/\(lower<=clock s ->P(Yj s))) \/(checked_frame_control(fun _=>false)allow target=true/\(lower<=clock s ->P(Yj s)))).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;auto|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[(In&_)|(Check&Bound)]];[left;exact(YAN _ _ Table _ _ _ _ C Step Closed)|left;exact(YlW8 _ _ _ _ _ _ Table C In Step)|].
assert(Enter:forall f args ls rt,allow f=true ->QJ.entry_call x f args q ls rt ->y=set_locals ls(dec_clock x) ->excludes_site bad closure q=true \/(YlW7 bad closure q=true/\(lower<=clock y ->P(Yj y)))).
{ intros f args ls rt Al En ->;destruct(Bodies f x args q ls rt C Al En)as[E|E];[left;exact E|right;split;[exact E|]].
intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkNm _ _))). }
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;right;split;assumption.
- right;right;tauto.
- right;right;split;[tauto|]. intro Cut;eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Cut|apply Bound;pose proof(evaluate_clock _ _ _ _ H);lia].
- destruct(negb _);right;right;tauto.
- assert(Al:allow f=true)by(destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check).
destruct(Enter _ _ _ _ Al ltac:(eassumption)eq_refl)as[E|E];auto.
- destruct(Enter _ _ _ _(proj1 Check)ltac:(eassumption)eq_refl)as[E|E];auto.
- right;right;split;[assumption|]. intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkNl _))).
- right;right;split;[exact Check|]. intro Cut.
eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Cut|exact(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H2)(YkNl _))))].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;right;split;[tauto|]. intro Cut. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Cut(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H0)(YkNm _ _))))). }
intro Cut;destruct Path as[Ex|[(_&Safe)|(Ck&_)]];[|exact(Safe Cut)|congruence].
pose proof(YaU _ _ Table target s target s(YJ _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Entered.
Lemma YlWA f:YeLs f=true ->List.In f(YeLr++YeLq).
Proof.
unfold YeLs,YuJ;intro H;apply List.in_or_app;apply orb_true_iff in H as[H|H];[left|right];apply existsb_exists in H as(n&In&E);apply bool_decide_spec in E;subst;exact In.
Qed.
Lemma YlWB {F}f(s:state 64 F)args b ls rt:code s=Yi ->YeLs f=true ->QJ.entry_call s f args b ls rt ->excludes_site YlW5 quiet b=true \/YlW7 YlW5 quiet b=true.
Proof.
intros C Al(vs&_&L&_);apply YlWA in Al;unfold lookup_code in L;rewrite C in L.
assert(T:forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>(excludes_site YlW5 quiet b||YlW7 YlW5 quiet b)%bool|None=>true end)(YeLr++YeLq)=true)by(vm_compute;reflexivity).
pose proof(proj1(List.forallb_forall _ _)T f Al)as X;cbv beta in X.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
apply orb_true_iff in X;exact X.
Qed.
  Lemma YlWC {F}(s x:state 64 F)p:code s=Yi ->reached YgE s p x ->item_mark p=true ->p=Yhj.
Proof.
intros C R Mk;pose proof(Yc3 item_mark YgE s x p C R Mk)as In;rewrite scan_items in In.
destruct In as[<-|[<-|[]]];reflexivity.
Qed.
Lemma YlWD {F}lower(s x:state 64 F)P:code s=Yi ->timed_frame lower YgE s P Yhj ->P(Yj s) ->reached YgE s Yhj x ->lower<=clock x ->P(Yj x).
Proof.
intros C Body Start At Cut;destruct entry_marks as(_& (Mk&In&T&_) & (_&Ck&_)).
refine(YkNn lower item_mark nothing YSv YgE s P T _ C _ _ _ Yhj x Ck Start At Mk Cut).
- intros f Bad;discriminate Bad.
- intros f vs p ls rt Bad;discriminate Bad.
- intros p Mp y t r Ay;pose proof(YlWC s y p C Ay Mp);subst p;exact(Body y t r Ay).
- intros p y q u Mp Ay Step;pose proof(YlWC s y p C Ay Mp);subst p.
exact(YlW8 _ _ _ _ _ _ T(YJ _ _ C _ _ Ay)In Step).
Qed.
Lemma YlWE q:List.In q Yxt ->YlW5 q=true/\checked_frame_control YeMm(YuJ YeLr)q=false/\ checked_frame_control item_mark nothing q=false/\checked_frame_control(fun _=>false)YeLs q=false.
Proof.
assert(T:forallb(fun q=>(YlW5 q&&negb(checked_frame_control YeMm(YuJ YeLr)q) &&negb(checked_frame_control item_mark nothing q) &&negb(checked_frame_control(fun _=>false)YeLs q))%bool)Yxt=true)by(vm_compute;reflexivity).
intro In;pose proof(proj1(List.forallb_forall _ _)T q In)as X;cbv beta in X;rewrite !andb_true_iff,!negb_true_iff in X;tauto.
Qed.
Lemma YlWF f:YuJ YeLr f=true ->quiet f=true.
Proof.
intro H;apply existsb_exists in H as(n&In&E);apply bool_decide_spec in E;subst;cbn[YeLr List.In]in In.
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.
Theorem YlWG {F}lower(initial s:state 64 F)P:code initial=Yi ->reached QG.entry_call initial YbB s -> (forall inner,reached YbB s YgE inner ->P(Yj inner) ->forall x,reached YgE inner Yhj x ->P(Yj x) ->YkNk lower Yhj x P(YuJ YeLq)) ->P(Yj s) ->forall q y,List.In q Yxt ->reached YbB s q y ->lower<=clock y ->P(Yj y).
Proof.
intros Code Root Writes Start q y Q At Cut;pose proof(YJ _ _ Code _ _ Root)as C.
destruct(YlWE q Q)as(Bad&O1&O2&O3).
destruct entry_marks as((T&_) &_& (K1&K2&_&K3)).
destruct(routed YeMm YlW5 _ quiet YbB s T YlWF C q y K1 At Bad O1)as(m&inner&Mm&Ai&In).
pose proof(YeMu initial inner m Code(reached_trans _ _ _ _ _ _ Root Ai)Mm);subst m.
pose proof(YJ _ _ C _ _ Ai)as Ci.
destruct(routed item_mark YlW5 nothing quiet YgE inner T ltac:(intros f X;discriminate X)Ci q y K2 In Bad O2)as(m&x&Mm' &Ax&Iy).
pose proof(YlWC inner x m Ci Ax Mm');subst m.
pose proof(QaJ.Yay _ _ _ _ Iy)as L1.
pose proof(QaJ.Yay _ _ _ _ Ax)as L2.
assert(Pi:P(Yj inner)).
{ refine(YkNw lower initial s P Code Root _ Start inner Ai ltac:(lia)).
intros i Ri Pi;exact(YkNv lower i P(YJ _ _ C _ _ Ri)(Writes i Ri Pi)). }
assert(Px:P(Yj x)).
{ refine(YlWD lower inner x P Ci _ Pi Ax ltac:(lia)).
intros z t r Rz Run Good Cz Pz.
refine(checked_timed_frame lower Yhj z P(YJ _ _ Ci _ _ Rz)(fun _=>false)YeLs(YkNt lower Yhj z P(YJ _ _ Ci _ _ Rz)(Writes inner Ai Pi z Rz Pz))_ Yhj K3 z t r(reached_root _ _)Run Good Cz Pz).
intros p X;discriminate X. }
pose proof(YJ _ _ Ci _ _ Ax)as Cx.
exact(YlW9 lower YlW5 YeLs quiet Yhj x P T Cx(YkNt lower Yhj x P Cx(Writes inner Ai Pi x Ax Px))YlWB q y K3 Px Iy Bad O3 Cut).
Qed.
Print Assumptions YlWG.
End Qdkd.
Module Qdke.
Import QC8.
  Import list.
Import pan_commonProps.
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
Import QaC QUy QHd Qc9P Qbl Qb2 QeD Qc4a Qas Qkn Qay8 QCK Qfy QZ QT Qag Qb7X QU Qaw QbU Qan Qaa QKb Qah Qg2 Qg8 QAG Qb6W QIz Qc4l Qc4b Qc4m Qbos Qbou Qc4n QzW QboU QQ QnO Qbh Qc57 Qai Qd6 QbG Qaf QJ Qab Qcy Qhj Qlt Qqv Qas2 QayT QY QaK QN Qat Qau QG QCv Qay Qxk Qc4t Qay9 QayN QlP QAd Qbot QayE Qc4o Qbpx Qc4q QvH QtF Qxc QiD Qc9T Qc5A Qt8 QuB Qae QcA QUY Qd2z.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import Qd30 QdIZ Qdkd.
  Definition YlWH {F}(y:state 64 F):Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,YkN y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YjK y bs tx buf arr/\ FLOOKUP(globals y)Ybw=Some(ValWord buf) /\w2n buf+64<=dimword 64.
Theorem site_cut_tail_at_items {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\Carry X u) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->Tables X u ->Tables X v ->Ydg u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yjjt cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbB scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfh owns lo bs arr buf a) -> (forall inner x s X key slot,reached YbB scan YgE inner ->Inv inner ->reached YgE inner Yhj x ->Inv x ->reached Yhj x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydg s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yca 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbB scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnK s tx a) ->Inv t) ->forall q inner,List.In q Yxt ->reached YbB scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index q0 y Q0 Ay Cy.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y5N u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yx6 u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnT u v msg E Sep).
- exact(conj(Yvc baseline u v tx wanted Obs(YFb u v tx wanted E))(YEJ scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Writes:forall inner,reached YbB scan YgE inner ->Inv(Yj inner) ->forall x,reached YgE inner Yhj x ->Inv(Yj x) ->YkNk lower Yhj x Inv(YuJ YeLq)).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh2v initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold YuJ,YeLq in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh2u scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct QayN.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTH initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qay9.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeN4 initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTI initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTF s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiE s outer key)by(exists outer;auto).
destruct(YhTD initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4l.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yjjt cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yjju cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(YhbF initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvc baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJB scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTE initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4m.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yjjt cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yjju cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(YhbG initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvc baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJB scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yj y)y(eq_sym(Id y))).
exact(YlWG lower initial scan Inv(proj1 M)Root Writes(Frames scan _(Id scan)AtStart)q0 y Q0 Ay Cy).
Qed.
Import list.
Import pan_commonProps.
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
Theorem site_cut_stable_tail(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>YhG u hp sources X/\YlX u bs bo buf(Yde sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(YbG scan msg ->Ymp u msg) /\YYF cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcO bentry bs ->YcO u bs) /\(Yow bentry bs bo arr tx buf wlo u/\(forall a,YC tx 72 a ->memory u a=memory bentry a))in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\Carry X u) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbB scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfh owns lo bs arr buf a) ->Yh5 scan tx hp outer sources ->88<=w2n(YD bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbB scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnK s tx a) ->Inv t) ->forall q inner,List.In q Yxt ->reached YbB scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(site_cut_tail_at_items lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YUX u v hp sources X E R)|split;[exact(YX1 u v bs bo buf _ E P)|split;[exact(conj(YhbZ scan u v bs tx sources E St)(YGe scan u v bs tx Mark(YLT u v bs tx E)))|]]].
split;[intro Seed;exact(Yh4E u v msg E(Hdr Seed))|split;[exact(conj(Yjjs cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload) (conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Yoa u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YN4 u v bs tx buf arr E Q)|split;[exact(YqJ u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgHb u v hp sources X R D B W)|split].
+refine(YhT3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YGe scan u v bs tx Mark _).
exact(YiQv u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yed u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(YhbY scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh4H u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload) (conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(YhbM u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhTf u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yed u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yezl u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhTe u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yed u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YC in G.
rewrite(W _ _ y Prefix ltac:(unfold YC;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YC;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YC;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhTO initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
    Import Qcn3 Qcn4 Qcn8 QZ Qcb QC8.
Import list.
Import pan_commonProps.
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
Import QaC QUy QHd Qc9P Qbl Qb2 QeD Qc4a Qas Qkn Qay8 QCK Qfy QZ QT Qag Qb7X QU Qaw QbU Qan Qaa QKb Qah Qg2 Qg8 QAG Qb6W QIz Qc4l Qc4b Qc4m Qbos Qbou Qc4n QzW QboU QQ QnO Qbh Qc57 Qai Qd6 QbG Qaf QJ Qab Qcy Qhj Qlt Qqv Qas2 QayT QY QaK QN Qat Qau QG QCv Qay Qxk Qc4t Qay9 QayN QlP QAd Qbot QayE Qc4o Qbpx Qc4q QvH QtF Qxc QiD Qc9T Qc5A Qt8 QuB Qae QcA QUY Qd2z.
Open Scope N_scope.
Import list.
Import pan_commonProps.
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
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
  Theorem site_initialized_cut_tail(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbB scan ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\YhG u hp0 sources X/\YlX u bs bo buf(Yde sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(YbG scan msg ->Ymp u msg) /\YYF cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcO bentry bs ->YcO u bs) /\(Yow bentry bs bo arr tx buf wlo u/\(forall a,YC tx 72 a ->memory u a=memory bentry a))) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in FLOOKUP(globals scan)Ybw=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfh owns lo bs arr buf a) ->Yh5 scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) -> (forall s X,reached YbB scan(Yh guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yh guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Ydg s bs tx buf arr msg owns X ->YYF cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybw=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnK s tx addr) ->YUQ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvH s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Yg3 s t X)t ->Ydg t bs tx buf arr msg owns(Yg3 s t X) ->YhG t hp0 sources(Yg3 s t X) ->YYF cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg3 s t X)sources watched) ->forall q inner,List.In q Yxt ->reached YbB scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(site_cut_stable_tail lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybw=Some(ValWord buf))by(rewrite(proj2(Yai _ _(proj1 builder_key_checks)YbB scan _ _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(proj1(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbC;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh0e s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YD bs/\len=Ydl(YD bs)arr).
set(extra:=fun b len=>(Yde sources b len \/YSh bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaV s bs)(block_rows++[YaJ])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybi s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaD s hu r).
{ pose proof(proj2(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(YhY s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypr s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->Yau ix=60 ->YaD s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yav extra r/\Yav extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya9 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yq r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Ydl;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Ydl;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Ydl;lia. }
destruct(Yiyd input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YvH s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgHc s t hp0 sources X(Yg3 s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0V t bs bo buf extra(Yde sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh0c s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YD bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YC,Ydl;lia. }
assert(WyT:forall y:word 64,YC(YD bs)(w2n bo-w2n(YD bs))y ->wlo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YC in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YC;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YC tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycd(YSh bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YW7 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yg3 s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaV t bs)block_rows os0).
{ apply(Y6z s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh0a);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybi t hpt r).
{ intros r I;apply(Yh0b s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye7 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtE t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya9 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yq r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YGe scan s t bs tx Mark _).
exact(Yiye input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvH s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqQ scan t bs tx sources).
{ refine(YhbX scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbG scan msg ->Ymp t msg).
{ intro Seed.
refine(Yh1Y s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4G s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcO bentry bs ->YcO t bs).
{ intro InitialIndex.
pose proof(Yiyi input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvH s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Yg3 s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvc baseline s t tx wanted Obs Observed)(YJB scan s t _ _ tx Snap E Outer))).
Qed.
End Qdke.
Module Qdkf.
Import Qau QC8.
Import list.
Import pan_commonProps.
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
Import QaC QHd QbpL QeD Qas QCK Qfy QT Qag QbU Qan QKb Qah Qg2 Qg8 QAG QzW QQ Qa9 QnO Qai Qaf QJ QY QN Qat QG QCv Qoq Qay Qxk QayN QvH QtF Qxc Qd3 Qd2x Qd30 Q7g.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import Qcmv Qd30 Qd2x QbX Qcb Qau QC8.
Import list.
Import pan_commonProps.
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
Import QaC QHd QbpL QeD Qas QCK Qfy QT Qag QbU Qan QKb Qah Qg2 Qg8 QAG QzW QQ Qa9 QnO Qai Qaf QJ QY QN Qat QG QCv Qoq Qay Qxk QayN QvH QtF Qxc Qd3 Qd2x Qd30 Q7g.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd30 Qdkd Qdke.
Theorem site_storage_loop(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbB scan ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let wanted:=scan_words start pl bo in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\YhG u hp0 sources X/\YlX u bs bo buf(Yde sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(YbG scan msg ->Ymp u msg) /\YYF cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcO bentry bs ->YcO u bs) /\(Yow bentry bs bo arr tx buf wlo u/\(forall a,YC tx 72 a ->memory u a=memory bentry a))) /\YbI u msg) /\Ym3 baseline u tx wanted/\Ykb scan u tx in FLOOKUP(globals scan)Ybw=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfh owns lo bs arr buf a) ->Yh5 scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YbG scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya6 start w) ->forall q inner,List.In q Yxt ->reached YbB scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Space.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeMf start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)YbB scan _ _(YJ _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh1a start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(YiyR cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(Yjjq cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End Qdkf.
Module Qdkg.
Import QWj QC8.
Import list.
Import pan_commonProps.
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
Import QaC QqT QUy QHd QeD Qas QCK Qfy QT QbU Qan QKb Qg2 Qg8 QAG QzW Qa9 QnO Qai QJ Qab QHB QCv QIF QaQ QN Qat QG Qay Qxk QvH QtF Qxc Qd3 QTh QJ4 Qau QaT Qd2r Qd30 Q7g.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import QbX QqT Qcb QWj QC8.
Import list.
Import pan_commonProps.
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
Import QaC QqT QUy QHd QeD Qas QCK Qfy QT QbU Qan QKb Qg2 Qg8 QAG QzW Qa9 QnO Qai QJ Qab QHB QCv QIF QaQ QN Qat QG Qay Qxk QvH QtF Qxc Qd3 QTh QJ4 Qau QaT Qd2r Qd30 Q7g.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd30 Qdkf Qdkd Qdke.
Theorem site_storage_from_accounts input ctxt s0 k sys scan ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbB scan ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let cut:=YdE arr in let wanted:=scan_words start pl bo in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydg u bs tx buf arr msg owns X/\YhG u hp0 sources X/\YlX u bs bo buf(Yde sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(YbG scan msg ->Ymp u msg) /\YYF cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcO bentry bs ->YcO u bs) /\(Yow bentry bs bo arr tx buf wlo u/\(forall a,YC tx 72 a ->memory u a=memory bentry a))) /\YbI u msg) /\Ym3 scan u tx wanted/\Ykb scan u tx in FLOOKUP(globals scan)Ybw=Some(ValWord buf) ->forall reserve X,YqO reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydg scan bs tx buf arr msg owns X ->YhG scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Yde sources b n) -> (forall p k,Yde sources p k ->w2n fence<=w2n p) ->Y2I cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcO bentry bs ->YcO scan bs) ->Yow bentry bs bo arr tx buf wlo scan -> (forall a,YC tx 72 a ->memory scan a=memory bentry a) ->YbI scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfh owns lo bs arr buf a) ->Yh5 scan tx hp0 outer sources ->Yal bs tx ->w2n(YD bs)+52<=w2n bo ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbG scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya6 start w) ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) -> (forall p k,watched p k ->X p k) -> (forall item,YhB scan ws bs pl cut X item ->Yjjf scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->forall q inner,List.In q Yxt ->reached YbB scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Inc Context.
pose proof(YiR0 scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y2W scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yq ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yimo scan bs tx msg fence first bo buf dir owns(Yde sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhba scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbG scan msg ->Ymp scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh4F scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YYF cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLT scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YFb scan scan tx wanted eq_refl)(YTA scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Yicz;lia).
pose proof(site_storage_loop cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
exact Done.
Qed.
End Qdkg.
Module Qdkh.
Import QMg QtQ QCz Qzh Qat.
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
Import Qcb QcY QbX QqU Qer QRR QCL QuB Qcz QbV QYa QQX QN6 Qnq QBv QcD Qln QWW QVZ QBB Qsg Qlt QAN Qzh QXX QAd Qa8 QcA QMg QlL QMJ QUZ QCz QaC QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QnO Qai QJ Qab QHB QaQ QN Qat QG Qay Qxk QvH QtF QfQ Qd3 QJ4 Qcy Qau QaT QU QYQ Qbi QeP Q7g QVb Qd1.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXH Qd2f Qd2s QcnN QcnM.
  Import Qd33 QdIb Qdkg Qdkd Qdke.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(YdE arr)item p k \/Q p k in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqO reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydg u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybs b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybw=Some(ValWord buf) ->FLOOKUP(globals b)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbI b msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock mid ->YjK b bs tx buf arr ->Ye7 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya6 start ws ->YbG b msg ->Yj b=Yj en ->Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlC en dir ->Yaz en ws item ->YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->96<=w2n stop-w2n packet ->Yom tailfin en tx packet ->YCZ item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,mid) ->reached Ybs b YbB mid ->let High:=YdL(YdE arr)item in Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfh owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YPg arr buf tx packet msg c len) ->Yav Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjZ b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yh5 mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yde sources b n) /\ forall q y,List.In q Yxt ->reached YbB mid q y ->lower<=clock y ->YlWH y.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNq input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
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
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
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
intros q y Q0 Ay Cy;destruct(Loop q y Q0 Ay Cy)as(((X1&Tb&_&_&_&_&_&_&_& ((Pr&_) &_)) &_) &_).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,(w2n stop-w2n packet),msg,fence,first,owns,X1.
split;[exact Tb|split;[exact Pr|split]].
- rewrite(proj2(Yai _ _(proj1 builder_key_checks)YbB mid _ _(YJ _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay));exact KeyMid.
- pose proof(w2n_lt tx);lia.
Qed.
End Qdkh.
Module Qdki.
Import QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ Qaa Qat.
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
Import QWd QYs Qct.
Import QdB QFr.
Import Qcb QcY QqU QRR QCL QYa QQX QN6 Qnq QBv QcD Qln QWW QVZ QBB Qsg Qlt QAN Qb2 QQF QXX Qa8.
Import QMJ QUZ.
Import QaC QeD Qas Qfy QbU Qan Qg8 QAG Qa9 Qai QaQ QG Qay QvH Qd3 Qau QaT Qae QYQ QN QT QJ QaP Qcz QbV Qao QY Qab Qeg QeJ QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN Qaa QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg Qat.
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
Import QaC QcD Qcb Qb2 QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QcY Qai QJ Qab QqU Qsg QQX QBv QRR QN6 QBB QCL Qlt QN Qau QG Qay QAN QvH Qcz QbV Qae Qd3 QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QQF QXX Qa8 QMJ QdB Qct.
Import QFr QWd QUZ QYs QaT QUU Qtu Qfg Qsg QuC QY Qab Qae Qau Qb2 Qlt QeJ QO2 QIw Qcoh Qd0a QYQ QN6 QEX QaQ Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QvH Qfy Qdkh Qdkd Qdke.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,z) ->lower<=clock z ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbT sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjXU packet sys out en b bs pl rows n bo arr) ->YdS start en bs arr ->reached Ybs b YbB z ->exists tx msg fence first h0 outer sources,Yh5 z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q Yxt ->reached YbB z q y ->lower<=clock y ->YlWH y.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJX start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Yivv start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:Yb0 b hp ws item)by(change(Yb0(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(Yay _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YiwB start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key YiwC ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YNa _ _ _ Code Route key J).
exact(YNa _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yixd sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(YiwD start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybw=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybw=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixY sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yixe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yom tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y6r tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YiwK sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(Yixa sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y5i sys b(YBA sys en b AcOrigin(YEq en b Frame))Origin Pair0)as Pair.
destruct(Yixf sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdG b dir(YiS c l))by(intros c l[]).
assert(Limit0:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yp4 en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YUg item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Y0K sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgA pl bo a ->Yfh region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(Yy4 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YC p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfh;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YV3 sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End Qdki.
Module Qdkj.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qak Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
Open Scope N_scope.
Import Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai QeJ Qa8 QaP Qab Qxb Qiz QzM Qaf QaM QQ QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qdkd Qdke Qdki QzW QAd.
  Lemma YlWI {F}c(y:state 64 F):YlWH(YdT c y) ->YlWH y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Pr&K&Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(Y5N(YdT c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YN4(YdT c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Theorem YlWJ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YkNA start lower ->forall sys(z:S),reached QG.entry_call start Yaf sys ->reached Yaf sys YbB z ->forall q y,List.In q Yxt ->reached YbB z q y ->lower+1<=clock y ->YlWH y.
Proof.
intros D start U P Scans sys z Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(Yay _ _ _ _ Ry);lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YkwI sys z(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3;pose proof(Yay _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(Yyk input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdS start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJX start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(YjIo start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(Y0b out start sys o inc inc bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(Qdki.builder_directory out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(Y0b out start sys o inc b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected(YjXZ out sys inc b bs pl rows n bo arr Frame Work)). }
exact(All q y Q Ry Ty).
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem YlWK:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z ->forall q y,List.In q Yxt ->reached YbB z q y ->YlWH y).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 1 _ Ycw)(Yl6 1 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At q y Q Ry.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+1)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(YkNC input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YlWI 1 y(YlWJ input ctxt s0(k+1)0 D U1 P1 Scans(YdT 1 sys) (YdT 1 z) (Yi4 1 _ _ _ _ Root) (Yi4 1 _ _ _ _ At)q(YdT 1 y)Q(Yi4 1 _ _ _ _ Ry) (N.le_add_l _ _))).
Qed.
End Facts.
End Qdkj.
Module Qdkk.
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
Import QN QT QU Qa6 Qmk QQ Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QQ QZu.
Import list.
Import QwA.
Import QN QT QU Qbb QfR Qab QaP QQ QJ QZu Qeg.
Import panSem.
Import Qfy QbL QJ QaX QQ Qaz QT QU QN QdL QaR Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6.
Import words alignment.
Import QQ QJ QN QT QU Qbs QaH QaX QaT Qhf QbY Qab Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import alist.
Import QcF Qj1 Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas QQw Qau Qbs QN QT QJ QU QQ QaX QaT Qab QbL.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbL QU QaX.
Import QNp Qb0x QQ QaH QfG QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau QU Qaz Qbs QhS QcYL QcYM QT QQ QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ QOc QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M Qas Qou Q0Q Qlr Qha QiW QcO QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ Qig QcZC QcY0.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT QU Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRo QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab QU.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qj1 Qau QDN.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ QU.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb QN QkT.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QT.
Import QU Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qpe Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgV QmJ QSN.
Import FrameIterationWork Qa4 QaR QhQ QoF Qrb.
Import Qqn QoQ Qha Qaz Qbz Qa3 Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu.
Import BBCopy.
Import QoV Qou Qhn Qbq Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6g QUT.
Import Qcpi Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 Qj1.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QdB Qab QaP QT QU QQ QJ QN QEL Qau Qit Qas QaT QDz Qt8 QPS QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QaH.
Import Q9k Q6Q Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QJ QN QT QU QQ QbY Qiz.
Import Q0S Qcq2 QaX.
Import QaZQ QaY3.
Import QQG.
Import Qa8.
Import QcF QaP QU QEL Qc7 QkC QdB Qq7 QJ Qab QQ QN QT QaT QcvB QcvD QctM QF0 Q6Q Q2P Qau QdDs Qc3V QqP QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QaM QdDr QdDv QdDw QdE0 QdDu QdEO QdEk QdFg.
Import QdBi Qau.
Import QaR Qe7 QU QT QN QQ QdX Qgf Qaz QJ QbZ QaT Qau QcIv QcIz QdEk QcJZ QRi.
Import QdDY QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH.
Import QuK Qqo Qi2 Qe4 Qe7 Qhz.
Import QDw QbZ QaR.
Import IRPreSettled.
Import Qpu Qbb QfR.
Import QN Qgb QZ0 QZH Qj1.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QmM Qhl Qgv Qj7 Qh7.
Import Qru SiteTracker Qi7.
Import QJ Qeg QwA Qab QaM QT QU.
Import QaP ProtectedGlobal.
Import QaT.
Import Q0d QUi Qa8 Qau QQ Q3M QatZ QdVQ Qc6 QcM QEp QdVL QdVM QdVN QdVS QdVT.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YIs(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YIs in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl7r k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl5N;[reflexivity|apply(Yl5R 12);vm_compute;reflexivity|apply Yl5K;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YIs))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl7J _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yfl X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YpS s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Yl7Y s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YJz;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YNZ s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Yl7Y s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YsL).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmT by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8U en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yfl X s0 s1 heap rows R out)by(apply(Ypy X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yq r)32)by exact(YNZ s1 s2 _ _ eq_refl eq_refl(Yl7U s1 heap r 32 M1 Row B32)).
assert(O2:YpS s2(Yq r)(fun l=>R l 24))by(change(YpS s1(Yq r)(fun l=>R l 24));refine(Y8h s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHR s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsL).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmT,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmT,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YsL).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmT by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite YmT by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YsL).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl7J _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yj u=Yj s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YsL]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yxs u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJz;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YYC s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End Qdkk.
Module Qdkl.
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
Import Parameters.
Import QN QT Qbb QfR Qae QaP Qat QZ0.
Import alignment.
Import Qau Qa8 QG.
Import QN QT QQ Qae Qab Qgb Qi7 QJ QaP Qat QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qrl Q6M Q8y QXJ Qg7 QaBb QaT Qeg QmM Qhl Qgv Qj7 Qh7.
Import QdVQ Quj SiteTracker.
Import QQ Qab QJ QN QT QayT Qfy Qac.
Import list.
Import alist.
Import panSem.
Import Qfy QbL QG QJ QaX QQ Qaz QT QN QdL QaR Qae Qab Qe7 QbZ Qrl Qao Qbb Qgn Qa6.
Import words alignment.
Import QG QQ QJ QN QT Qbs QaH QaX Qae Qac QaT Qhf QbY Qab Qau Qfw Qa8 Qat QbL Qfv QfG Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP Qas Qt8.
Import SiteTracker.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas Qat Qau Qbs QN QT QJ QG QQ QaX Qae Qac QaT Qab QbL.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import QNp Qb0x QQ QaH QfG Qac QJ Qab Qfv QN Qae Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qaz Qbs QhS QcYL QcYM QT QQ QaH Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qat Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV Qpg.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qat Qeg.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau Qat.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S Qae QbRZ Qac.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb QN QgU QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qac Qgk Qfs Ql8 Qae Qa3 Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgV QsT QgU Qpy QmJ QSN.
Import QuC.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qaz Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QfY QcB Q8f.
Import QcHv Qiz.
Import Qcpi QsN.
Import QcpU.
Import Qfy Qeg QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QYL QZl.
Import QZB.
Import QZP QZ5 Qac QdB Qab QaP QT QQ QJ QN QEL Qau Qat Qit Qas QG Qae QaT Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH.
Import QrT Q9k QSO QbY QXe QPX Qcq4 Qtu.
Import QQG Qcq9 QG QJ QN QT QQ Qac QbY Qae Qiz.
Import Q0S Qcq2 QaX.
Import QaZQ QaY3.
Import QQG.
Import Qa8.
Import QcF QaP QEL QbQ3 Qc7 QkC Qpg Qany QdB Qq7 QJ Qab QQ QG QN QT Qac QaT QcvB QcvD QctM Qau Qae QdDs QqP Qcq4 QPX Qcq3 QcO QdDy Qcv5 QdDc QdDd QdDe.
Import Qiz Qfy Qat ProtectedGlobal.
Import SiteTracker QrT QXe.
Import QzX Qtu QdDY QdDz QaM QdDr QdDv QdDw QdE0 QdE1 QdEO QdEk QdFg.
Import QdFk QdBi Qpg Qau.
Import QaR Qe7 QT QN QQ QdX Qgf QzV Qaz QJ QbZ QaT Qau QcIv QcIz QdEk QcJZ Qae.
Import QdDY QdFk QcJJ QcJT QdIP QdKB Qs1 QdKF QdKH QfR.
Import QuK Qqo Qi2 Qe4 Qe7 Qhz.
Import QDw Qaz QbZ QaR.
Import IRPreSettled.
Import Qpu.
Import SiteTracker Qi7.
Import QaM.
Import ProtectedGlobal.
Import Q0d Qa8 Qau QN QT Qa6 Qmk Qbb Qrl Qab Qhl QaT.
Import Qat Qac QaP QQ Qae QJ Qeg QdVQ QcM QayT Qdke QdVT QdVS Qdkk QdVL QdVM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YlWH y ->calm y(Yh guestFn_idx_start_storage)Yl7t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl7u y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbB z ->reached YbB z(Yh guestFn_remove_storage_write)y ->YlWH y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeNA start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl7c y hp dir _ _ M AS)(YeLh y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbB z ->reached YbB z(Yh guestFn_add_storage_write)y ->YlWH y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeN4 start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl7c y hp dir _ _ M AS)(YeLh y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdkl.
Module Qdkm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qxp Qap Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QaM QQ QbM Qac QJ QN QG Qak Q1f Qic Qtu QC9 Qms QzX QF0 QY QNr QL1 QfQ QAF Qfy QaT Qau QdIW QCC QdIi QiD QdPn QdPl Qdkd.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPi QdPl QdTa Qc6 Qj6 QdPm.
Import QdWk IRPreSettled Qdj9 QdjA.
Import words alignment.
Import QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap QbQ FrameIterationWork QY QJ Qak.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdWk QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVS Qdkk Qdkl QdVL Qdj9 IRPreSettled QdjB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7t else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Definition low_price:N:=Eval vm_compute in match cquote YlTQ row_quote row_open row_rows quick_call 60 Yhj with Some n=>n|None=>0 end.
Print low_price.
Local Opaque YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Lemma low_checked:match cquote YlTQ row_quote row_open row_rows quick_call 60 Yhj with Some n=>n=?low_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YlWL:N:=1948857181402522.
Lemma YlWM:forallb(fun p=>match row_quote p with Some n=>n<=?YlWL|None=>false end)Yxt=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlWN:YlWL<=YlTQ.
Proof. vm_compute;discriminate. Qed.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7t) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z ->settled YbB z witness_rate YlTQ Yhj low_price).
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
pose proof low_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl7T YbB z witness_rate YlTQ row_quote row_open _ row_rows _ quick_call _ 60 Yhj _ Q).
- intros p n Qp;exact(YhI _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YhI _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q Yxt ->floor_ok q=true ->(forall y,reached YbB z q y ->calm y q b) ->settled YbB z witness_rate YlTQ q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlWM q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(Yl7Q YbB z witness_rate YlTQ q n b(YhI _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl _ Calm).
exact(N.le_trans n YlWL YlTQ Y YlWN). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
  Definition low_scan_byte:N:=Eval vm_compute in(YE outer_loop+(economical_price+row_cost low_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YE outer_loop+(economical_price+row_cost low_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlTU(economical_price+row_cost low_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlTU 0 0).
rewrite N.mul_assoc;unfold YlTU;rewrite N.mul_0_r.
revert H;generalize((YE outer_loop+(economical_price+row_cost low_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybv C YbB z Yhj economical_price ->normal_paid C YbB z Yhj low_price ->Yd8 C z YbB(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YZk C z _ _ _(YlTY C z(economical_price+row_cost low_price 1747626)tx out m M H(YlTX C economical_price YbB z low_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdkm.
Module Qdkn.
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
Import Qas QXF Qfy Qan QKb Qg8 Qai QHB QaQ QG QvH Qau QaT Qae QYQ QN QT Qaf QJ QaP Qcz QbV Qao QY Qab Qeg QUi Qcmm Qcin Qcml QlL Qcmn QnI Qms QC9 QT2 Qu4 QIN QfQ Qcmo QNr QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg.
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
Import Qcb Qas Qfy QT Qan QKb Qg8 Qai QJ QbX Qab QqU Qsg QQX QBv QHB QRR QN6 QBB Qlt QN Qau QG QAN QvH Qcz QbV Qae QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB.
Import QFr QWd QUZ QYs QXF QaT QUU Qtu Qic Qsg Qag Qaf QY Qab Qae Qau Qlt QO2 QIw Qcoh Qd0a QYQ QN6 QEX QaQ Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QvH Qfy Qdkh Qoq Qcnf QdIw Qcz.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdkd Qdke.
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,z) ->lower<=clock z ->reached Ybs b YbB z ->YkPz start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,Yh5 z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q Yxt ->reached YbB z q y ->lower<=clock y ->YlWH y.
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
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End Qdkn.
Module Qdko.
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
Import Qa8 QaP Qab Qxb Qiz QzM Qaf QaM QQ QbM QJ QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QcO Qic Qai QbS QbV QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR QXI QdJ2.
Import panSem.
Import panProps.
Import QT QQ QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ QY Qe7 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPl QbV QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT.
Import Qab Qaf QdPp QdQ0 QdPo QdPq QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QuH QwR QcL QcK QeT Qdk QdQ1 QdTc QdPl QdTd Qdkd Qdke Qdkn Qdkj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YB QG.entry_call start(lower+1).
Hypothesis P:YA QG.entry_call start(lower+1).
Hypothesis Seeds:YbR start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem outer_entries sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbB z ->forall q y,List.In q Yxt ->reached YbB z q y ->lower+1+1<=clock y ->YlWH y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(Yay _ _ _ _ Ry);lia).
pose proof(Yac _ _ _ D)as Base.
destruct(Ykwe sys0 z(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkQ2 input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qdkn.system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
exact(All q y Q Ry ltac:(lia)).
Qed.
End At.
Theorem YlWO:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall z,reached sys_body sys YbB z ->forall q y,List.In q Yxt ->reached YbB z q y ->YlWH y).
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
intros z At q y Q Ry.
exact(YlWI 2 y(outer_entries input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 z) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ At)q(YdT 2 y)Q(Yi4 2 _ _ _ _ Ry)(N.le_add_l _ _))).
Qed.
Check Ycw. Check YeF.
End Qdko.
Module Qdkp.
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
Import QT QQ QN QbZ.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 Qev QJ Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QcM.
Open Scope N_scope.
Import QDw.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QEp ProtectedGlobal Qev QdVT QKV QdVL.
Section Gaps.
Context {F:Type}.
Definition gap(p:prog 64):=forall(s t:state 64 F)r,mapped s->has_heap s->evaluate(p,s)=(r,t)->settles r=true->room t=room s \/room t+32<=room s.
Lemma gap_dec key sh e q:gap q->gap(Dec key sh e q).
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.
Local Abbreviation key:=(strlit "heap_ptr").
Lemma same {s t:state 64 F}:FLOOKUP(globals t)key=FLOOKUP(globals s)key ->room t=room s/\(has_heap s->has_heap t).
Proof.
intros A;split;[unfold room,Yo8;rewrite A;reflexivity|].
intros(low&hp&E&H);exists low,hp;rewrite A;auto.
Qed.
Lemma gap_seq p q:globals_check key(routine_keeps_global key 8)p=true ->gap q ->gap(Seq p q).
Proof.
intros O Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[a u]eqn:L.
destruct(@same s u(globals_check_sound key _(YuO key 8)p O s u _(proj1 M)L))as[A B].
destruct a;[injection E as<- <-;auto|].
rewrite<-A;exact(Q u t r(YI _ _ _ _ L M)(B H)E S).
Qed.
Lemma gap_bind x sh f args q:routine_keeps_global key 8 f=true->gap q->gap(DecCall x sh f args q).
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite(proj1 M)in L.
destruct(@same s z(YuO key 8 f P vs body ls rt L(set_locals ls(dec_clock s))z _(proj1 M)B))as[A Y].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;pose proof(Q en y o(YI _ _ _ _ B M)(Y H)Qe S)as X;change(room en)with(room z)in X;rewrite<-A;exact X end.
Qed.
Theorem YlWP:gap(Yh guestFn_idx_start_storage).
Proof.
apply gap_dec;do 3(apply gap_seq;[vm_compute;reflexivity|]).
apply gap_bind;[vm_compute;reflexivity|].
apply gap_seq;[vm_compute;reflexivity|].
change(gap(YqP true));intros s t r M H E S;right;exact(proj1(Yl7s s t r M H E S)).
Qed.
End Gaps.
End Qdkp.
Module Qdkq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 Qgf Qy4 QwR QXI Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM QJ QN Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QiD QdPj QdPn QdPl Qdkd Qdki.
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
Import QuK Qqo Qi2 Qe4 QiD QJ Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM QdPl QdTa Qc6 Qj6.
Import QdWk IRPreSettled Qdj9 QdjA.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QJ.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qj6 QdWj Qyd.
Import IRPreSettled QdWk QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVS Qdkk Qdkl QdVL Qdj9 IRPreSettled.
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
Import QuK Qqo Qi2 Qe4 QiD QJ Qe7 Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM QdPl QdPn.
Import Qgf IRBackCapBuilderShift Qj6.
Import Qab QdPp QdQ0 QGF QdPo QdPq Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QwR QdQ1 QdTc QdPl QdWk Qyd.
Import QdXC Qdj9 IRPreSettled QdjA.
Import QdTd QdjC QdVL Qdkm Qdko.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdkp.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl Yxt)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:List.In q Yxt ->row_quote q=Some n ->Ybv witness_rate root start q n ->floor_ok q=true -> (forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)YlWM q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(Yl7Q root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(Yew _ s t r Fl M H E(YOZ r S))as(Rt&Ht);split;[|exact Ht].
destruct(YlWP s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(YOZ r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YlWL<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in*;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yhj with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yhj with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Definition low_system_tail:N:=YlTZ economical_price lean_price.
Definition low_system_literal:N:=Eval vm_compute in YQn low_system_tail.
  Print low_system_literal.
End Qdkq.
Module Qdkr.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe4 QcK QcL Qgf QjG Qxp Qap Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QaM QQ QbM Qac QJ QN QG Qak Q1f Qic Qtu QC9 Qms QzX QF0 QY QNr QL1 QfQ QAF Qfy QaT Qau QdIW QCC QdIi QiD QdPn QdPl Qdkd.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbQ QbZ.
Import extra.
Import list.
Import QuK Qqo Qi2 Qe4 QiD QJ QY Qe7 Qap Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM Qfy QcM Qac QdPi QdPl QdTa Qc6 Qj6 QdPm.
Import QdWk IRPreSettled Qdj9 QdjA.
Import words alignment.
Import QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap QbQ FrameIterationWork QY QJ Qak.
Import QaM QdX Qfb Qik Qga Qoe QdJH Qlx Qn1 QkI QcK QcL Qgf Qc6 QcM Qw3 QbZ QdKi QiD QDw.
Import Qrf Qj6 QdWj QyQ Qyd.
Import IRPreSettled QdWk QdKg Qfb Qga QdJH.
Import QcM QDw QEp.
Import List.
Import QbQ.
Import Qdkd Qdkj QdVT QdVS Qdkk Qdkl QdVL Qdj9 IRPreSettled QdjB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qdkm Qdkq.
Local Opaque YoV sharp_rows Yez paid_quote YaN YqY full_rate YKs changed squote cquote Yhj.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z ->settled YbB z witness_rate lean_extra Yhj lean_price).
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
- assert(Body:forall q b,List.In q Yxt ->floor_ok q=true ->(forall y,reached YbB z q y ->calm y q b) ->settled YbB z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlWM q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbB z q n b In Qq(YhI _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)Yxt)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)Yxt)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YHe _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)Yxt)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
  Definition low_scan_byte:N:=Eval vm_compute in(YE outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YE outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlTU(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlTU 0 0).
rewrite N.mul_assoc;unfold YlTU;rewrite N.mul_0_r.
revert H;generalize((YE outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybv C YbB z Yhj economical_price ->normal_paid C YbB z Yhj lean_price ->Yd8 C z YbB(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YZk C z _ _ _(YlTY C z(economical_price+row_cost lean_price 1747626)tx out m M H(YlTX C economical_price YbB z lean_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdkr.
Module Qdks.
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
Import Qva Qasa QaM QaL Qfy QXC QcM QdPi QdKh QdPn.
Import HostMemory.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab QcK QcL Qdk Qxp Qak Qaf QdPo QdPp QdPr QdTb Qyd Qc6.
Import QdWk IRPreSettled QdjC QdjB.
Import QGF QdkY QdkZ Qdkq Qdkr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Opaque Ycz YbB source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in Qdkr.low_scan_byte+(YE account_loop+account_row_price)/120+1.
Eval vm_compute in(low_builder,low_both,Qdkr.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+Qdkr.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YE account_loop+account_row_price<=(low_both-Qdkr.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:Qdkr.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YE account_loop+account_row_price)low_both Qdkr.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->forall d,(forall z,reached Yaf sys YjD z ->room sys<=room z+d) -> (forall z,reached Yaf sys YbB z ->room sys<=room z+d) ->Ybv lean_builder_rate Yaf sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(transaction_taken Ycw YeF) (Yad _ _(YkwQ Ycw YeF)(Yad _ _(transaction_delta Ycw YeF) (Yad _ _ economical_rate(covered_low_row Ycw YeF))))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yaf sys YjD s)in At;change(Yd8 lean_builder_rate s YjD(low_builder+low_both*d)).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yao(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yao(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YZk lean_builder_rate s YjD _ _(builder_counted lean_builder_rate s(scan_base+Qdkr.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YGi witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YhI _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
  Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->forall d,(forall z,reached Yaf sys YjD z ->room sys<=room z+d) -> (forall z,reached Yaf sys YbB z ->room sys<=room z+d) ->Ybv rate Yaf sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(Ybk _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YGi lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End Qdks.
Module Qdkt.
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
Import QN QT QaP QJ QG QaT QkC QbY Qoy QaEx Qh5 Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QhR QaM Qc7 QdJP.
Definition warm_site(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new") |_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site[] (Ydn false)with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma YlWQ {F} mark p target:prefix_target mark[]p=Some target ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YOe(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+exact(IHp2 Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail).
Qed.
End Qdkt.
Module Qdku.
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
Import QN QT QQ QaP Qae QJ Qaf QY QG QaS QaT Qch Qaq QbI Qav QlJ QkC QfT QbY Qci Qfj Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 Qdr Qpa QdJP Qdkt QiP Qfe.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new") |_=>false end.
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
End Qdku.
Module Qdkv.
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
Import QN QT Qax QQ QaP QJ Qce QaT QkC QbY QaEx Qh5 Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 QdJP.
Definition binding k n half q:=DecCall k One(strlit "htab_new")(YHS n half)q.
Lemma YlWR {F} root(start s t:state 64 F)k n stride half q ret h:Ybno n stride half=true ->mapped s ->heap_at s h ->reached root start(binding k n half q)s ->evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+Yau stride half<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in*.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
cbn[YHS extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkVi in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkVh en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qdkv.
Module Qdkw.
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
Import QN QT QQ QaP Qad Qae QJ Qaf QG QaT QkC Qcv QbY Qoy Qac QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qc7 QdJP Qdkt QiP Qdku Qdkv.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start(Ydn false)s ->heap_at s h ->evaluate(Ydn false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yn t ptr/\ w2n h+5968<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydn false)s t h ret warm_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YlWR _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YlWR _ _ c tc(strlit "ak")52 56 8 key_rest ret hc ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yh2 key_rest d td(w2n hd)ret(YJ _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yn;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(Yau 24 32)with 4248 in Lb;change(Yau 56 8)with 1720 in Ld;lia.
Qed.
End Qdkw.
Module Qdkx.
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
Import QN QT QQ QaP Qad Qae QJ QY QG Qbk QaT QaD QkC Qcv QbY Qak Qoy Qac Qar QdJO QaEx Qh5 Qaz Qap Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJP Qdkw.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start Yaf s ->mapped s ->YaI s h fp sp ->YbA h fp sp ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+row_bytes<=w2n h'<=w2n Yy.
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
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YdI st ->evaluate(YdI,st)=(None,u) ->sourceBase<=YSR st/\YSR st+row_bytes<=YSR u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVp start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yn st h)in Ph.
destruct(YaB YE YdI st)as(k&W).
destruct(YaiF st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
destruct(Yh2(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkVf start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVs _ _ Ph),(YkVs _ _ Hu);split;[exact Low|lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSR s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSR s ->YSR s+row_bytes<=YSR u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSR u)1 27968)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qdkx.
Module Qdky.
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
Import QN QT QQ QaP Qad QJ QG QaT Qaw QkC QbY Qb7 QcE QaEx Qh5 Qaz Qap Qab Qai QkH.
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
Import QN QT QG QQ QJ Qaw QcE Qb7 Qai Qe4 QiD Qfy QcL Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcE Qb7 Qai Qe4 QiD Qfy QcL QVt QdJ4 QdJ5 Qdk Qgf QaR QbZ QdJP Qc6 QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QfH Qad Qdkx.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ybv C QG.entry_call start YdI b ->YbY QG.entry_call start Yet(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdI u ->has_heap u).
{ intros u Ru;destruct(YkVp start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yan tx_guard s)eqn:En.
2:{ change Yet with(While tx_guard YdI)in Work;rewrite YaR in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Entry:has_heap s/\ room s<=251658241).
{ unfold Yan in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start YdI(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(YkVp start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(Yvq s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard YdI(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YE5 YdI eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YE(While tx_guard YdI))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:Yx9 C YdI b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End Qdky.
Module Qdkz.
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
Import QN QT QQ QaP Qad QJ QG QaT QaD QkC QbY Qci Qar QaEx Qh5 Qap Qab Qai QkH.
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
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy QVt QdJ4 QdJ5 Qgf QaR QbZ QdJP Qc6 QcM Qar.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad Qdkx Qb8 QaD.
Theorem YlWS {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YaO u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ eapply(Yli(YkZ "process_unchecked_system_transaction")start u YaO 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(Yvq u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ybv C QG.entry_call start YdI b ->Ybv C QG.entry_call start Yet(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdI(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&Heap); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YE5 YdI eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YE(While tx_guard YdI))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End Qdkz.
Module Qdl0.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qac Qhf QaJ QbY QdW Qb8 QhF QdG Qab Qcg Qay Qhi QaZM QeB QaZP QaE.
Definition journal_output_regions key log bo arr b n:=YL8 key bo arr b n \/ (b=log/\n=YP).
Import Qk7.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall st,reached QG.entry_call start YaO st ->YaK 2717909712(globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(YcxX input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yctu Yk7 Yon b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YJL first hdr bo)by(change(YJL(Yj first)hdr bo);rewrite Frame;exact Layout).
assert(O:Ypi first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Ypi(Yj first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ym4 input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YD bs)in*.
assert(Initial:YcB first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycxe input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yay _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(Yfo start st b(proj1 M)Seen Visit)as ->.
change(YaK 2717909712(globals(Yj b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End Qdl0.
Module Qdl1.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.
Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdSf Qb8 QbY Qbg QaW Qav Qdo Qe9 Qc7 QY QG QN QT QJ Qaf QQ QaS Qai QP0 Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdl0 QdW QcHy Qie.
Definition YlWT(p:prog 64):=match p with While _(DecCall _ _ f _(Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition YlWU f:=Ycci f&&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry YJK YlWT anywhere)(functions guestAst)=true/\ Yfu YJK YlWT anywhere QG.entry_call=true/\Yfu YJK YlWT anywhere Yet=false/\ forallb(YaF YlWT Qc7.writer_family)(functions guestAst)=true/\ YD7 YaO=true/\ forallb(YaF YlWT YlWU)(functions guestAst)=true/\excludes_site YlWT YlWU YjV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlWV input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start Yet s ->YaK 2717909712(globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfz _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc3 YJK _ _ _ _ C R Mark)as Z;rewrite Yl3N in Z;destruct Z as[<-|[]].
pose proof(YJ _ _ C _ _ R)as Cb.
refine(YpQ YlWT YaO b s Yet 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaU _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(YjV,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(Y16 b _ Yk7 Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
refine(journal_floor input ctxt s0 k _ 0 D _(N.le_0_l _)U P b R).
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End Qdl1.
Module Qdl2.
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
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy QVt QdJ4 QdJ5 Qgf QaR QbZ QdJP QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdl1 QdJP Qdkx.
Definition YlWW b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ybv C QG.entry_call start YdI b ->Ybv C QG.entry_call start Yet(4+YlWW b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdI(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0)as(X&Heap); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YE5 YdI eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YE(While tx_guard YdI))with 4 in X.
destruct(YlWV input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(YkVs s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold YlWW;nia|exact Heap].
Qed.
End Qdl2.
Module Qdl3.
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
  Import QcM.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=b+C*room s.
Lemma paid_dec root(start:state 64 F)key sh e q n:finish_paid root start q n ->finish_paid root start(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Ybv C root start p a ->finish_paid root start q b ->finish_paid root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
pose proof(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End Qdl3.
Module Qdl4.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QdSW QdSe QdSf Qdfr.
  Import Qdfu QcM QbY Qb8 Qgf Qdfv QdPR.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YE p+(a+0))else if bool_decide(f=request_name)then Some(YE p+(d+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>YiK 1(YnW(Some b)(pool c a b d j q)) |Datatypes.S j,Seq l q=>YiK 1(YnW(item c a d l)(pool c a b d j q)) |Datatypes.S j,Dec _ _ _ q=>YiK(YE p)(pool c a b d j q) |_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:YbY QG.entry_call start Yv5 bloom_call_price.
Hypothesis Calls:Yao2 QG.entry_call start c.
Hypothesis Sys:Ybv C QG.entry_call start YvI a.
Hypothesis Req:Ybv C QG.entry_call start request_program d.
Hypothesis Tx:Ybv C QG.entry_call start Yet b.
Definition enough p v:=forall n,v=Some n ->Ybv C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YrG;[exact Fl|exact(YlPz start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YvI,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qdl3.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qdl3.finish_paid C QG.entry_call start Qddw.YFo last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(YiK 1(YnW x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qdl3.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qdl3.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yet q)(pool c a b d(Datatypes.S j) (Seq Yet q)).
Proof. intro Q;refine(seq_ok Yet q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qddw.YFo(pool c a b d O Qddw.YFo).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaO(pool c a b d 15%nat YaO).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
exact end_done.
Qed.
End Block.
End Tail.
End Qdl4.
Module Qdl5.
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
Import QN QT QQ QaP Qad QJ QaT QkC QbY Qar QaEx Qh5 Qbt Qap Qab QkH.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw7 Qddo Qddp Qddq Qddt Qev Qbt QJ Qad.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->blocks s<=31457280)->YbY root start Yhm b ->let g:=fst YanO in let c:=YE(While g Yhm)in YbY root start(While g Yhm) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yn7 YE g Yhm(fun st k=>mapped st/\ reached root start(While g Yhm)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhm(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YE5 Yhm eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlNV(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma YlWX {F}(s:state 64 F):YZ s ->blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,Yo8;rewrite Ph;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n h)(w2n Yy))High).
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n Yy)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End Qdl5.
Module Qdl6.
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
Import QT Qbf Qap QN QbR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw7 QuK QxZ Qdl5 Qddq Qddp.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YE(While g body)+row)*31457281).
Definition ridge_work(update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y2P update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiK YnW Yyj option_map].
f_equal;repeat match goal with|-context[YE ?p]=>let n:=eval vm_compute in(YE p)in change(YE p)with n end;unfold ridge_work;lia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b: (forall s,reached root start ridge s->blocks s<=31457280)->YbY root start Yhm b ->reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yhm Y2P ridge_extra YanR guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->blocks s<=31457280)->YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->YbY root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YcA2 _ _ _ _ U R)as Env.
apply(YVZ root start(ridge_extra(340+update))(Y2P update digest)Env); [apply ridge_loop;[exact Lim|];exact(YMX root start _ _ Env Yhm _(YSD _) (YcA5 update digest))|exact(ridge_reflects update digest)].
Qed.
End Qdl6.
Module Qdl7.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm QdJ9 QbY QJ Qi2 QcL Qgf QdJA Qx0 QA3 QdPe QdK9 QxZ QfO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcE Qb7 Qdk Qdl5 Qdl6 Qddq.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw) (Yad _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
intros st At;exact(YlWX _(YlNR _ _ 0 M B Un P(N.le_0_l _)At)). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "compute_requests_hash",Qdft.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match YmB(over header_layers)2(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:YmB(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ykbd _ _ _ _ payload_checked).
refine(YRu _ _ _ _ _ _ _ QdJA.requests_decl(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydy;exact(Qdft.requests_hash_work _). }
refine(YRu _ _ _ _ _ _ _ requests_known(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydy;exact(Ykba _ _ _ _(Ykbg _)requests_checked). }
refine(YRu _ _ _ _ _ _ _ Ykvv(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydy;exact(Ykvu _). }
exact(YRu _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End Qdl7.
Module Qdl8.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qii QaS9 Qae Qad Qak QaB QaIk QaN QaZ.
Lemma YlWY {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yccs,s)=(None,t) ->exists top,Yn t top/\ w2n hp+64<=w2n top/\ w2n top<=w2n Yy.
Proof.
intros M H Cap E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycd4 en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ya2 _ _ _ _ Body)as(x&A&Rest).
destruct(Ya2 _ _ _ _ Rest)as(y&B' &Adv).
destruct(Ybm _ _ _ _ A)as(_&Gx).
destruct(Ybm _ _ _ _ B')as(_&Gy).
exists(Yab hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn[evaluate_body]in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as<-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdl8.
Module Qdl9.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qii Qae QdO QaIk Qdl8 QaS0 Qbt Qaz Qap Qbf QdPe.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp")then Some QdPe.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match Ydp wd_env Yccs with Some n=>n|None=>0 end.
Lemma YlWZ F:@Yb7 F YE Yccs row_fee.
Proof.
refine(Yeg wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _)eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros[= <-];rewrite Ykvv in D;injection D as _<- _;exact(Ykvu F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(YE Ycco+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F)hp r k:mapped s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->evaluate(Ycco,s)=(r,t) ->r<>Some TimeOut ->source_work YE Ycco s=Some k ->k<=YE Ycco+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun(p:state 64 F)n=>mapped p/\ exists h,Yn p h/\ w2n h<=2952790016/\ n=rank h).
eapply N.le_trans.
- refine(Yn7 YE(Yc8E "nwd")Yccs inv row_fee _(rank hp)s r t(conj M(ex_intro _ hp(conj H(conj Cap eq_refl))))E Nt k W).
intros p n v out mid(Map&h&Ph&Lim& ->)Guard Nz Cl Body GoodBody;split.
+exact(fun j=>YlWZ F(dec_clock p)out mid j Map Body GoodBody).
+pose proof(YfF Yccs eq_refl _ _ _ Body)as Exit.
destruct out as[o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(YlWY(dec_clock p)mid h Map Ph Lim Body)as(top&Pt&More&Cap').
exists(rank top);split.
*change(w2n top<=2952790016)in Cap';unfold rank;lia.
*exact(conj(YI _ _ _ _ Body Map) (ex_intro _ top(conj Pt(conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End Qdl9.
Module QdlA.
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
Import QN QT QQ QaP QJ QG QaT QkC QbY Qci Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaS0.
Definition YlWa(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem YlWb {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start Ycco u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yli YlWa start u Ycco lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdlA.
Module QdlB.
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
Import QaR Qe7 Qaz QbZ QT QN QdX Qs1 QBz QBT QdJ7 QjJ Qqo QdIm Qbf QbY QJ Qi2 Qgf Qx0 QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qdl7 Qdl9.
Definition YlWc(_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using YlWc(over header_layers) (Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YlWc(over header_layers) (Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Print payload_price.
End QdlB.
Module QdlC.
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
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork Qbf.
Import QBS.
Import QiX QdX QC2 Qga QcM.
Import words.
Import QDf Qrk Qik QdJH.
  Import QdaC QnZ Qoe QaM Qa6Y QxM Qdft QxI Qfb Qga QdaF.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdaF.all_price trial_text(request_map,[])100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Yds F(YaN request_map).
Proof.
apply YwX;[exact(YkaV F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdft.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem YlWd {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _)) (QdaF.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
End QdlC.
Module QdlD.
Import alist.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QWQ Qav.
Import Qie QaSh QdlC.
Definition hash_entry(p:prog 64):=match p with|DecCall _ _ f _(DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(k=strlit "cat") |_=>false end.
Definition outside_hash f:=Ycci f&&negb(bool_decide(f=strlit "compute_requests_hash" \/f=strlit "execute_block")).
Definition YlWe(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests") |_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(YaF hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlWf:prog 64:=Eval vm_compute in match enclosing_on_spine YlWe hash_entry outside_hash(Yh guestFn_payload_header)with|Some q=>q|None=>Skip end.
Lemma YlWg:enclosing_on_spine YlWe hash_entry outside_hash(Yh guestFn_payload_header)=Some YlWf.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match YlWf with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YlWh:YlWf=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End QdlD.
Module QdlE.
Import alist.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qak Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QbH Qbp Qav.
Import QaSh QdlC QdlD Qfb QaYw.
Definition hash_rest:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YlWi {F}(s en:state 64 F):code s=Yi ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(YfB _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run(DecCall(strlit "mark")One(strlit "heap_mark")[]hash_rest)s q u)in Edge.
inversion Edge;subst.
- eapply(YeP _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaU _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq(Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma YlWj {F}(s en:state 64 F):code s=Yi ->reached after_request_encoding s req_body en ->exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt/\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(YfB _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YlWi;assumption].
- pose proof(YaU _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity)Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End QdlE.
Module QdlF.
Import alist.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QdlC Qfb QaYw.
Lemma YlWk {F}(s:state 64 F)hp n ls rt:code s=Yi ->n<=5 ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord hp;ValWord(n2w n)]) ->QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt ->knows(set_locals ls(dec_clock s))five.
Proof.
intros C Bound Req(vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
intros x a u;cbn[five rassoc];destruct(QdX.Ydr x(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End QdlF.
Module QdlG.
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
Import QN QT QQ QaP QJ QG QaT QkC QbY Qci Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdlD.
Theorem YlWl {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YlWf u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yli YlWe start u YlWf lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdlG.
Module QdlH.
Import alist.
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
Import QN QT QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qak Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QbH Qbp Qav.
Import QdlC QaSg QdlD Qfb QaYw QdlE QdlF.
Lemma YlWm {F}(s en:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached YlWf s req_body en ->knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite YlWh in At.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(YeP _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(YaU _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _=>destruct(Yceg st t hp v M H Cap E)as(n&top&Bound& -> &_)end.
destruct(YlWj _ _ Cu Rest)as(ls' &rt' &Call& ->).
eapply YlWk;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdlH.
Module QdlI.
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
Import QN QT QQ QaP QJ QG QaT Qah Qaw QkC QbY QaEx Qh5 Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qddq QJ QcK QcL Qy8 QfF QDa QEl QahB QafW Qahf Qahh.
Theorem live_inputs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start ridge s->YdY4 start s).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLN)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs2 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7Q start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
exact(YdY5 input ctxt s0 k D(YdY8 input ctxt s0 k D Sites Entries)).
Qed.
End QdlI.
Module QdlJ.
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
Import QN QT QU QQ QaP Qad QJ QaT QkC QbY Qar QaEx Qh5 Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw7 Qddo Qddp Qddq Qddt Qev QJ Qad QhC Qdx QcW Qahf Qar.
Definition left {F}(s:state 64 F):=Ya0G s(strlit "n")-Ya0G s(strlit "i").
Definition balance {F}(s:state 64 F):=N.min 10485760(N.min(blocks s) (left s)).
Lemma YlWn {F} (start s u:state 64 F)v:mapped s ->YZ s ->YdY4 start s ->eval s(fst YanO)=Some(ValWord v)->v<>n2w 0 ->evaluate(Yhm,dec_clock s)=(None,u)->balance u<balance s.
Proof.
intros M A(h&arr&n&H&Tree&Arr&Nn&Small&Space&_)G Nz B.
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
destruct(YanQ(dec_clock s)u M B)as(w&Ad&Inside).
unfold YanP in Ad;rewrite(YuZ(dec_clock s)_ _ _ _ 16 Arr I)in Ad;injection Ad as<-.
destruct A as(hp&fp&sp& (Ph&_) &_&High&_).
destruct Tree as(p&root&live&kinds& (out&dst&sec&Hp&_&_&Room&_) &_).
rewrite Ph in Hp;injection Hp as<-.
change(w2n hp<=2952790016)in High.
assert(Addr:2701131776<=w2n arr+w2n i*16).
{ destruct Inside as(L&_);change(2701131776<=w2n(YgU arr i 16))in L.
unfold YgU in L;rewrite<-(n2w_w2n arr),<-(n2w_w2n i),word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia);exact L. }
assert(Width:blocks s=(2952790016-w2n hp+7)/8).
{ unfold blocks,lift,Yo8;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High);destruct(N.ltb_spec 2952790016(2952790016-w2n hp));[lia|rewrite N.add_0_r;reflexivity]. }
pose proof(Yhx(strlit "n")Yhm 0 eq_refl(dec_clock s)_ Nn)as Fixed.
pose proof(Yhx(strlit "i")Yhm 1 eq_refl(dec_clock s)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
assert(L:left s=n-w2n i/\ left u=n-(w2n i+1)).
{ unfold left;rewrite(Ya0I _ _ _ Nn),(Ya0I _ _ _ I),(Ya0I _ _ _ Fixed),(Ya0I _ _ _ Step).
replace(i+n2w 1)%w with(n2w(w2n i+1):word 64)by(rewrite<-word_add_n2w,n2w_w2n;reflexivity);repeat rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);split;reflexivity. }
pose proof(YlNV(dec_clock s)u M B)as Drop;change(blocks u<blocks s)in Drop.
unfold balance;lia.
Qed.
End QdlJ.
Module QdlK.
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
Import QN QT QQ QaP QJ QaT QkC QbY Qar QaEx Qh5 Qbt Qap Qab QkH.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw7 Qddo Qddq Qbt QJ QdlJ Qahf Qar.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->YZ s/\YdY4 start s)->YbY root start Yhm b ->let g:=fst YanO in let c:=YE(While g Yhm)in YbY root start(While g Yhm) (c+(c+b)*(1+10485760)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yn7 YE g Yhm(fun st k=>mapped st/\ reached root start(While g Yhm)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhm(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YE5 Yhm eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as[Arena Live];exact(YlWn start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End QdlK.
Module QdlL.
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
Import QT Qbf Qap QN QbR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw7 QuK QxZ QdlK Qahf Qar Qddq.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YE(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y2P update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiK YnW Yyj option_map].
f_equal;repeat match goal with|-context[YE ?p]=>let n:=eval vm_compute in(YE p)in change(YE p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b: (forall s,reached root start ridge s->YZ s/\YdY4 start s)->YbY root start Yhm b ->reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yhm Y2P ridge_extra YanR guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->YZ s/\YdY4 start s)->YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->YbY root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YcA2 _ _ _ _ U R)as Env.
apply(YVZ root start(ridge_extra(340+update))(Y2P update digest)Env); [apply ridge_loop;[exact Lim|];exact(YMX root start _ _ Env Yhm _(YSD _) (YcA5 update digest))|exact(ridge_reflects update digest)].
Qed.
End VariableRoom.
End QdlL.
Module QdlM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR Qaz.
Import finite_map.
Import QN QT QJ QaFi Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QdK0 QdK2.
Import SourceSemantics.
Import QfA QaFi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK3.
  Definition YlWo:N:=31457280.
Definition YlWp(w:word 64):=w2n w<2952790016.
Lemma YlWq(w:word 64)i:w=(n2w 2701131776+n2w i*n2w 8)%w ->i<3888119741 ->YlWp w ->i<YlWo.
Proof.
intros E B. unfold YlWp,YlWo.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change((2701131776+i*8)mod 18446744073709551616<2952790016 ->i<31457280).
rewrite N.mod_small by lia;lia.
Qed.
Global Opaque YlWo.
Definition triple_limit:= (YlWo+6)/3+1.
Definition cells_plus:=List.map Ykah(List.seq 0(N.to_nat(YlWo+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->YlWp w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlWq w i E B Low)as Hb;clear B Low.
assert(In:forall j,j<YlWo+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold Ykah;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YCD w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (YlWo+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->YlWp w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlWq w i E B Low)as Hb;clear B Low.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold Ykah;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->YbuX w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End QdlM.
Module QdlN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QJ QU QnL QiN QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K Qaz.
Import finite_map.
Import QN QT QmT QiN Qa6K QU QJ QaO QnL QaFi Q1e QaFk QaFn QaFq Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK4 QaFv QaK5 QdK0 QdK2.
Import SourceSemantics.
Import QaFi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK3 QdZS QdlM QdZU.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdK3.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlWp(YcCj u "node").
Theorem triple_rounds f m r t:rounds YeD Ydz walking f m r t ->r<>Some TimeOut ->Yre(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y2E entry(f i) /\evaluate(Ydz,dec_clock(f i))=(None,f(S i)) /\Y2E entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(Ykaq _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yre(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yre(f(S i))"level"<Yre(f i)"level" \/ (Yre(f(S i))"level"=Yre(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybf(strlit "klen")Ydz eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(Ykaa level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yre(f(Datatypes.S(b+i)))"level"=Yre(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCj(f i)"node");set(sl:=fun i=>YcCj(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YKM _ _ _ N);exact D. }
assert(SmallNode:forall i,(i<cells+extra_cells+3)%nat ->YlWp(x(b+i)%nat)).
{ intros i Hi;apply CursorLow;exact(proj1(proj1 Rounds(b+i)%nat ltac:(lia))). }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YKM _ _ _ N),(YKM _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(Ybud(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YKM _ _ _ N),(YKM _ _ _ S);exact(Data c). }
destruct(YlEx(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)YbuX x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed;[apply Dom|apply SmallNode];lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YlEz(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yre(f(Datatypes.S(b+i)))"level"<Yre(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YKM _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(Ykal _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(Ykal _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(Ykal _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YKM _ _ _ N')in*;rewrite(YKM _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(Ykal _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;[apply Dom|apply SmallNode];lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ YbvA(f(b+(i+q))%nat)=YbvA(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YKM _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(Ykal _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Ykag YeD Ydz walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCu entry _ _ R1 R2).
*apply Ykap;intros k K;cbn[YcCs List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YKM _ _ _ U),(YKM _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YKM _ _ _ U),(YKM _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybvf;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End QdlN.
Module QdlO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QJ QU QnL QiN QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K Qap Qaz.
Import finite_map.
Import QN QT QmT QiN Qa6K Qa6P QU QJ Qap QaO QnL Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK4 QaK5 QdK0 QdK2.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdK3 QdZJ QdZM QdZN QdlM QdlN.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While YeD Ydz.
Local Abbreviation walking:=(QdK3.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlWp(YcCj u "node").
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydz,dec_clock s)=(None,u) ->Y2E entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydz,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YE Ydz(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydz,dec_clock s)=(None,u) ->walking u ->source_work YE Ydz(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yre s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YE loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YlEq YeD Ydz walking last 268(fun z=>Yre z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(Ykaq _ _ _ Run Rep);subst res.
destruct(Ykar entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(Ykaq _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(YlEp(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yre u "level"<Yre a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yre u "level"=Yre a "level").
{ apply remaining_frame;[exact(Ybf(strlit "klen")Ydz eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top CursorLow f m r t Rounds NT Top)as M.
change(YE(While YeD Ydz))with 4 in Cost;nia.
Qed.
End Count.
End QdlO.
Module QdlP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QnQ QaM QJ QcW QU QnL QiN QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QgE QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QmT QiN QnQ Qa6P QcW QU Qb4 QO8 QQ QJ Qap QgE QnL Q1e QaFk QaFn QaFo Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK4 QaFv QaK1 QaK5 Qa7m QG Qbt QdK3 QdIr QdIp QaQv Qh0 QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydz.
  Import QdlO QdlM.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2E s u ->exists w,eval u YeD=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[YeD YvF eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition heap_walk(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->YlWp(YcCj u "node")) /\ forall u v,I u ->reached root start(While YeD Ydz)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Ydz,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:heap_walk s ->reached root start(While YeD Ydz)s ->mapped s ->Y2E s s ->Qb4.Ybr s(While YeD Ydz)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While YeD Ydz)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydz(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeD Ydz u w G Nz ltac:(lia))). }
refine(QdlO.priced_descent s extra 64 last_row next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run YeD Ydz a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(YcaC start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOs start s(proj1 M0)At)as(len&L&Small).
unfold YNM at 1 in Rest;unfold Yva in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb4.Ybr(set_var key v s)q n) ->Qb4.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPe;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While YeD Ydz)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb4.Ybr s(While YeD Ydz) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YE(While YeD Ydz)+(YE(While YeD Ydz)+last_row)*1).
{ eapply(Yn7 YE YeD Ydz(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run YeD Ydz s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Ybvj _ _ Rn)|exact(Bad(YcCY(dec_clock s)u Rn))]. }
change(YE(While YeD Ydz))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While YeD Ydz) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:heap_walk(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->Qb4.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbH0 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While YeD Ydz)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIW(While YeD Ydz) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:Ybuz Ybuy entry).
{ intros key In;cbn[Ybuy List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybuc entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End QdlP.
Module QdlQ.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaO Qgb.
Import QaX QAn QbL Qgb QmT QdL.
Import QaMN QQc QaQw Qzz QaUR QaSn Qgh.
Import QaUb QdlM QdlP QaK4.
Theorem YlWr(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s hp live kinds root slot node key len level ptr size,Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->Ydq s h hp live kinds ->(Yj9 track)s hdr ->Ycgd s live kinds root slot node ->Yek s h hp live kinds key len ->YkE s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->heap_walk start s.
Proof.
intros M B Low Ext initial hp live kinds root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0 Room Hi.
set(Inv:=fun s:state 64 F=>exists root slot node key len level ptr size,Ya s(strlit "result")root/\Ya s(strlit "slot")slot/\Ya s(strlit "node")node/\ Ydq s h hp live kinds/\Yj9 track s hdr/\ Ycgd s live kinds root slot node/\Yek s h hp live kinds key len/\ YkE s key len level ptr size/\w2n level<=w2n len/\indexed_node_data s h live kinds/\ YmM h ptr size/\Yhc s arr h count).
exists Inv;split.
{ exists root0,slot0,node0,key0,len0,level0,ptr0,size0.
exact(conj R0(conj S0(conj N0(conj P0(conj T0(conj C0(conj K0(conj A0(conj F0(conj D0(conj V0 Desc0))))))))))). }
clear initial root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0.
split.
{ intros s(root&slot&node&key&len&level&ptr&size&_&_&N&Pool&_&Cursor&_).
rewrite(YKM _ _ _ N). unfold YlWp.
assert(L:node=n2w 0 \/live node)by(destruct Cursor as[(_&L&_)|(_&_&_&Ch)];[right;exact L|exact Ch]).
destruct L as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold YcY in Size;destruct(kinds node);lia. }
intros s u(root&slot&node&key&len&level&ptr&size&Res&Sl&N&Pool&Table&Cursor&Buf&Keys&Bound&Data&Range&Desc)At Go Pos Row Active.
assert(C:clock s<>0)by lia.
assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Ydz(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+unfold Ya in Active;rewrite Off in Active;injection Active as Bad;vm_compute in Bad;discriminate.
+assert(Next:reached QG.entry_call start(While YeD Ydz)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcaG start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydz=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydz Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exists pub,next,child,k,l,lev,v,n.
exact(conj Result(conj Sl0(conj Nd(conj P(conj T(conj(or_intror(conj Vpub(conj Slot(conj Link Ch)))) (conj KeyB(conj(conj K(conj L(conj Lv(conj V Size))))(conj Fit(conj Du(conj Range Vu))))))))))).
Qed.
End QdlQ.
Module QdlR.
Import Qac QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj QiN.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qgb QmT QdL QnL.
Import QaMN QQc Qzz QaSn Qgh.
Import QdlM QdlP QdlQ QaK4 QdK3 QaUH QaUZ.
Theorem YlWs `{pair_check:DescriptorPairCheck} {F}
(start s:state 64 F)h hp live kinds node key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->Ya s(strlit "node")node ->Ydq s h hp live kinds ->YfI live node ->Yek s h hp live kinds key len ->YkE s key len(n2w 0)ptr size ->indexed_node_data s h live kinds ->YmM h ptr size ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->heap_walk start(QdlP.init s).
Proof.
intros M B Nd Pool Live Buf Keys Data Range Desc Room Hi.
set(entry:=QdlP.init s).
assert(N:Ya entry(strlit "node")node)by(unfold entry,QdlP.init,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkE entry key len(n2w 0)ptr size)by(unfold entry,QdlP.init,YkE,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
assert(Small:YlWp node).
{ destruct Live as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold YcY in Size;unfold YlWp;destruct(kinds node);lia. }
destruct(classical_dec(node=n2w 0 \/kinds node=leaf_block))as[Stop|Continue].
- exists(fun u=>u=entry);split;[reflexivity|split].
+intros u ->;rewrite(YKM _ _ _ N);exact Small.
+intros u v ->At Go Pos Row On.
assert(G:eval entry YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvF eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Ydz(dec_clock entry))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|lia]]).
assert(Active:~inactive(strlit "go")v).
{ intro Off;unfold inactive,Ya in*;rewrite On in Off;injection Off as Bad;vm_compute in Bad;discriminate. }
assert(Nz:node<>n2w 0)by exact(proj1(Ykal _(Ykao _ _ _(path_mapped _ _ _ _ M Site)N Row Active))).
destruct Stop as[Z|Leaf];[contradiction|]. destruct Live as[Z|In];[contradiction|].
assert(Buf0:Yek entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_row start(dec_clock entry)v h hp live kinds node key len(n2w 0)ptr size arr count M B Site N eq_refl Pool In Leaf Nz Buf0 Args Data Range Desc Room Row)as(r&_&_&Off).
contradiction.
- destruct Live as[Z|In];[exfalso;apply Continue;left;exact Z|].
assert(Nz:node<>n2w 0)by tauto.
assert(Kind:kinds node=extension_block \/kinds node=branch_block).
{ destruct Data as(_&_&Edges);specialize(Edges node In);destruct(kinds node);tauto. }
exact(YlWr false start h(n2w 0)arr count M B(N.le_0_l _) (framed_tracked_typed_extension_rows_closed false start h(n2w 0)arr count M B)entry hp live kinds(n2w 0) (n2w 0)node key len(n2w 0)ptr size eq_refl eq_refl N Pool I(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Hi).
Qed.
End QdlR.
Module QdlS.
Import QaOC QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qar Qgb.
Import QaX QAn Qap QbL Qzz QRE Qgb QaMN QdL Qgh QaUI QaTY QbZ QaKw QaLo.
Local Opaque guestAst Yi evaluate.
Import Qac QdlR QdlP Qar Qaz Qap.
Theorem insert_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKP s h ->memory s h=Word node ->YZ s ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhc s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysw,s)=(None,t) ->source_work YE Ysw s=Some k ->k<=YE Ysw+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Ysw in change(source_work YE p s=Some k)in W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YA6 _ _ _ _ _ E)),Run in W.
destruct(YaB YE pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkE entry key len(n2w 0)vp vl)by(unfold entry,YkE,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(YlWs start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YE Ysw+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YE Ysw+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdlS.
Module QdlT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QU Qt2 QaTk Qan QaKw QaLo QY9 Qgh QaM QQ QJ Qzz QG QaTY QgE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdlS QdlP Qar QbZ Qaz Qap.
Definition arm_fee:=YE YwZ+(YE Ysw+capped_insertion).
Theorem arm_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwZ s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKP s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmM h ptr len ->len<>n2w 0 ->Yhc s arr h n ->w2n arr+16*n<=w2n h ->YZ s ->evaluate(YwZ,s)=(None,t) ->source_work YE YwZ s=Some k ->k<=arm_fee.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyU Ysw,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym8 _ _ _ _ G)in Run.
rewrite YaR in W.
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(work_layer YE(source_work YE) (If guard YyU Ysw)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?YaR in W.
destruct(YaB YE Ysw s)as[j J].
pose proof(insert_return_price start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(YiK(YE YwZ) (source_work YE Ysw s)=Some k)in W;rewrite J in W;change(Some(YE YwZ+j)=Some k)in W.
assert(Eq:YE YwZ+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdlT.
