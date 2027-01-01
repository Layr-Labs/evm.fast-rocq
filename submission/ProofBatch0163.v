From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0119 ProofBatch0120 ProofBatch0020 ProofBatch0005 ProofBatch0161 ProofBatch0162 ProofBatch0154 ProofBatch0007 ProofBatch0040 ProofBatch0047 ProofBatch0054 ProofBatch0051 ProofBatch0012 ProofBatch0112 ProofBatch0039 ProofBatch0003 ProofBatch0152 ProofBatch0069 ProofBatch0068 ProofBatch0011 ProofBatch0034 ProofBatch0001 ProofBatch0153 ProofBatch0151 ProofBatch0158 ProofBatch0041 ProofBatch0159 ProofBatch0160 ProofBatch0156 ProofBatch0014 ProofBatch0157 ProofBatch0155 ProofBatch0043 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0044 ProofBatch0021 ProofBatch0065 ProofBatch0002 ProofBatch0009 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0026 ProofBatch0058 ProofBatch0023 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0145 ProofBatch0134 ProofBatch0129 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0028 ProofBatch0077 ProofBatch0024 ProofBatch0139 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0053 ProofBatch0089 ProofBatch0128 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0087 ProofBatch0086 ProofBatch0131 ProofBatch0146 ProofBatch0061 ProofBatch0025 ProofBatch0144 ProofBatch0032 ProofBatch0029 ProofBatch0052 ProofBatch0070 ProofBatch0130 ProofBatch0078 ProofBatch0076 ProofBatch0074 ProofBatch0060 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0085 ProofBatch0075 ProofBatch0135 ProofBatch0062 ProofBatch0037 ProofBatch0073 ProofBatch0046 ProofBatch0118 ProofBatch0141 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0113 ProofBatch0111 ProofBatch0055 ProofBatch0056 ProofBatch0049 ProofBatch0072 ProofBatch0117 ProofBatch0038 ProofBatch0050 ProofBatch0071 ProofBatch0127 ProofBatch0008 ProofBatch0079 ProofBatch0143 ProofBatch0105 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0064 ProofBatch0104 ProofBatch0132 ProofBatch0124 ProofBatch0101 ProofBatch0097 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia List Relations ZArith FunctionalExtensionality Arith Classical.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdXP.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QdUs QdXL QdXM QdXN QdXO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdX.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Ycp ->w2n(d+n2w 9)%w+1<=w2n p<=Ycp+9 ->a<=7070000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop): (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YNd _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Ycp/\w2n st9+1<=w2n p<=Ycp+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Ycp in*;lia);lia]);assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7070000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdXP.
Module QdXQ.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qs1 QsA Qkk QcJH QcJJ QcJK Qpi QcJP QcJO QcJQ QcJR QcJS QcJT QcJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Import QcJZ QdUs QdXP QdXI QdIT QdXJ.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdIR.spec_ok list_tail s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdIT.body_ok list_tail s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(Cap u R))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdXQ.
Module QdXR.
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
Import Qb4 QaR Qe7 QT QN QQ QdX QcL Qgf Qdk QeT QzV QzZ QdIN Qaz QJ QbZ QaT Qbh Qau QaE QcIv QcIz QdEk QcJZ QdIO Qcc QcIw QdEB QcA QRi Qae Qaw Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybr:=(Qb4.Ybr).
Import QdIQ.
  Import QdXK QdXQ QdXJ.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybr s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YPC _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbT caller bo arr pl rows n bs cell ->Yk7T caller bs low arr ->Ybr(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMR caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaJ]) ->exists r,YaV caller bs row r/\YaD caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk4g caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaJ]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaJ]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qau.Yq r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qau.Yq r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YKF X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yhsg X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkML YeF)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaR in Work;exact(N.le_trans _ _ _(YkMK _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkMS start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdFw.YkBz input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yac _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdXR.
Module QdXS.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmJ Qgf QdOY QdOd QdSG QdSU QdSV FrameIterationWork QJ.
Open Scope N_scope.
Import QdPR QdWc.
Import QdXH QdKI QdXR.
Definition YlBi:=replaced union_phases AccessCheck YkcI.
Lemma YlBj:YK7 YlBi.
Proof. exact(YEd _ _ _ union_phases_ok YkcL). Qed.
Definition YlBk:=replaced YlBi AccessList QdXR.few_list_literal.
Lemma YlBl:YK7 YlBk.
Proof. exact(YEd _ _ _ YlBj QdXR.access_list_few). Qed.
Definition union_quote:=QdOY.clock_quote(Ykq6(Yhy5 YlBk)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YWt baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(YlAx _ YlBl). Qed.
Print lowered_bound.
Eval vm_compute in(Yhy5 YlBk,QdXR.few_list_literal).
End QdXS.
Module QdXT.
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
Import QcL Qgf Qll QzV QaR QbZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QA3 QtT Qrf QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QAi QBu QBd Qx0 QBh.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y3n cached.
Proof.
refine(Ykbh refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Definition YlBm:N:=Eval vm_compute in match Yke9 table_limit QA3.set_price(over cached)YWL with Some n=>n|None=>0 end.
Lemma YlBn:Yke9 table_limit QA3.set_price(over cached)YWL=Some YlBm/\dead_cost replay<=YlBm.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yke9 QA3.set_price over YWL YlBm cached.
Theorem YlBo:phase_ok StateRoot YlBm.
Proof.
refine(Ybk _ _ _(Yad _ _ YkMM(Yad _ _ cached_prices_ok(Yad _ _ YkOT(funded_mpt _ YkeN))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaR in Work;exact(N.le_trans _ _ _(YkMK _ _ en j Z Work)(proj2 YlBn)).
- refine(funded_root_paid replay en table_limit QA3.set_price YWL(over cached)_(Counts en At _)_ _ _ _(proj1 YlBn)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(reached_trans _ _ _ _ _ _ At As)).
Qed.
Print YlBm.
End QdXT.
Module QdXU.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmJ Qgf QdOY QdOd QdSG QdSU FrameIterationWork QJ.
Open Scope N_scope.
Import QdPR QdWc.
Import QdXH QdXS QdXT.
Definition YlBp:=replaced YlBk StateRoot YlBm.
Lemma YlBq:YK7 YlBp.
Proof. exact(YEd _ _ _ YlBl YlBo). Qed.
Definition union_quote:=QdOY.clock_quote(Ykq6(Yhy5 YlBp)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YWt baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(YlAx _ YlBq). Qed.
Print lowered_bound.
Eval vm_compute in(Yhy5 YlBp,YlBm).
End QdXU.
Module QdXV.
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
Import QBS QiX Qlx QpY QcM Qj6 QC2 QcR Qua Qga QuG QLX QLL QDf Qvf QFd Qtg QMr QMo Qtk QMs QMt QdU9.
Open Scope N_scope.
Local Opaque walk known YbW Yez.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybv witness_rate root start p n ->Ybv lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycq witness_rate root start(QfH.Ybp hot_layers) ->List.Forall(Ycf lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YCW(hot_rows++Y2B lean_rate m).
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
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=YbW gs in YwB lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya0 root start)gs ->Ycq witness_rate root start(QfH.Ybp hot_layers) ->Ybv lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yh9 _ _ _ G)_ Check).
unfold split_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkfQ _ _ _ _ G)].
Qed.
Definition exit_rows m:=YeL lean_rate(known m sharp_rows)Yez 200 YIt[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yez(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yir)].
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
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:Ymh YR(Yh guestFn_destroy_storage)Yir ->YjS Ye6 ->Yx9 lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ybk _ _ _(Yad _ _(Yad _ _ Given(Yad _ _ Sm scratch_inside_rounds)) (Yad _ _ hot_environment(Yad _ _ YS6 undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya0 YR s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycq witness_rate YR s(QfH.Ybp hot_layers)).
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
End QdXV.
Module QdXW.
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
Import QjW QB4 Qxw QT Qkt Qex Qa4 QaP QQ QdL QHs QBb Qgk Qem.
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
Import QG QgV Qfa QcO QN QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf QcK QcL Qdk QeT Qa3 Qkw Qdu QcM QfH QKu Qua QpY QtU.
Import QtU.
Open Scope N_scope.
Import ListNotations.
Import QoG QJc Qfa.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QfH QdUB QMR.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)rate cheap) ->Yx9 rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yd8 rate s YR dear) ->Yx9 rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear terminal YEc(YEc+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Split)(Yad _ _(Yad _ _(Yad _ _ Dear Done)Ykgi) (Yad _ _ Ycw(Ykfs _ 3(Yad _ _ Ycw YeF)))))).
intros input ctxt s0 k((D&Rounds) & ((Row&Fin) &Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold YeT in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykfr input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Ykge 98 cheap dear terminal rate ltac:(lia)Pay(Ykkr input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)Row Fin _ _ _ Fund).
intros s t q Me G;exact(Ykgf s t q Me G).
Qed.
Import Quf QtB QdU9 QdXV QdUA.
Definition low_total:N:=Eval vm_compute in ledger_total 98 Ykkx done_exit revert_exit YEc(YEc+98).
Theorem low_frames:YjS Ye6 ->Yx9 lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 Ykkx done_exit revert_exit YEc(YEc+98)).
refine(system_rated_frames _ _ _ _ _ _(done_rate G)(revert_dear YvO G)(finished_dear YvO G));vm_compute;discriminate.
Qed.
End QdXW.
Module QdXX.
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
Import QN QT QaP QJ QG QaT QkC QbY QaEx Qh5 Qaz Qab.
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
Import QN QT QG Qe4 Qfy QcK QcL Qgf QJ QcM QfH.
Import QdOm QdPD Qkw QkI QGY QdKf QcK Qgf QJ QxI.
Import QcL FrameIterationWork Qtg QtK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QG8 Qyz QkI QdXW QdU9 QdU8 Qtk Qkw QGY.
Lemma sign_check:YdY(YkhF lean_rate(Ykf5 Ykz))YkhM=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkhF Ykf5.
Theorem delegation_paid_lower:Ykhw ->covered_starts(fun _ _ s0 k=>Ybv lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)YkhM).
Proof.
intros O;refine(Ybk _ _ _(Yad _ _ O Yl5g));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(Ya0(Yh guestFn_set_delegation)s)Ykz).
{ constructor;[refine(YdM _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(YkhK(Yh guestFn_set_delegation)s lean_rate(Ykf5 Ykz)_ YkhM(Yel _ _ sign_check)s(reached_root _ _)).
exact(Ykf8 _ _ _(YEk(Yh guestFn_set_delegation)s Ykz Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",YkhM)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yi3 YrP)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yi3 YrP)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ya0 root start)YrP ->Ybv lean_rate root start(Yh guestFn_run_frames)low_total ->Ybv lean_rate root start(Yh guestFn_set_delegation)YkhM ->Ycq lean_rate root start(Ybp low_rows).
Proof.
intros G R D;refine(Ykse lean_rate root start[] (Yi3 YrP)chain_names(YAO root start YrP G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YzH lean_rate root start[(strlit "set_delegation",YkhM)]_ _ _ _);[refine(YzH lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof YfuC as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjy YDS YDp ->YI3 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya0 QG.entry_call start)YrP/\Ycq lean_rate QG.entry_call start(Ybp low_rows)).
Proof.
intros A C;pose proof(low_frames(YkiO(Y9E YR _ _ A)C))as R.
pose proof(delegation_paid_lower(YkiP(Y9E(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Ybk _ _ _(Yad _ _(Yksv A C)(Yad _ _ R D))).
intros input ctxt s0 k(G&Hr&Hd);cbv zeta;pose proof(Yksp _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdXX.
Module QdXY.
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
Import QG QN QaM QcO QJ Qab Qaw Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QG QN QJ QaT Qau Qas Qab ProtectedGlobal Qaw QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QcE Qb7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QG8 QcM QfH QdOm QdPD Qkw QkI Qgf QdL4 QdPE QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPQ QcE.
  Import QdXX QdXB QdPR QdPS QdJj QGF QdQ1 QdPr QdWa QdXC Qyd QdU9.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvI sys ->Ybv lean_rate YvI sys YcTE QdXC.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(Ybk _ _ _ QdXC.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YGi witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",QdXC.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yi3 system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yi3 system_list)system_rows YvI with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yi3 system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YYm(row_price[] (Yi3 system_list)system_rows YvI)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yi3 YrP low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(Ya0 QG.entry_call start)YrP ->Ycq lean_rate QG.entry_call start(Ybp low_rows) -> (forall sys,reached QG.entry_call start YvI sys ->YbY YvI sys merge_program Y34) -> (forall sys,reached QG.entry_call start YvI sys ->Ybv lean_rate YvI sys YcTE QdXC.system_builder_literal) ->Ybv lean_rate QG.entry_call start YvI system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(Ya0 YvI x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Yku6(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YkuA _ _ _ _ Rx a). }
pose proof(YAO YvI x system_list Gl)as E.
assert(Seed:Ycq lean_rate YvI x(Ybp system_seed))by exact(YkuF _ _ _ _ _ _ _ Yku7(Builder x Rx) (YkuC _ _ _ _ Rx _ _ Rows)).
pose proof(Ykse lean_rate YvI x[] (Yi3 system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Yksd lean_rate YvI x[] (Yi3 system_list)system_rows YvI system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjy YDS YDp ->YI3 ->YkuJ ->precise_builder ->Yx9 lean_rate YvI system_flat.
Proof.
intros G Bl M B;refine(Ybk _ _ _(Yad _ _(low_lists G Bl)(Yad _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
Definition checked_small:N:=Eval vm_compute in YkuL(YkZN system_flat).
Definition tail_small:N:=Eval vm_compute in YkuL(YkZM checked_small).
Lemma small_computed:YYm(YkZN system_flat)checked_small=true/\YYm(YkZM checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdWa.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QdWa.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjy YDS YDp ->YI3 ->YkuJ ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjy YDS YDp ->YI3 ->YkuJ ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkVO _ _ _ _ _ Sys u r z j At Mu(YkuK _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(YlBd _ u M B U P At));lia.
Qed.
End QdXY.
Module QdXZ.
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
Import QU Qab QcG QaM QaX QaE QaP Qw9 Qau Qng QaCn ProtectedGlobal QazW QbBw QazV Qap Qaz Qac.
Import QN QT QG QQ QJ Qe4 Qfy QcL Qgf QvS Qy4 QwR QXI.
Open Scope N_scope.
Import QN QT QG QQ QJ Qe4 Qfy QcL QvS Qy4 QwR QXI QdIu QdJ4 QdJ5 Qdk Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 Qbf FrameIterationWork QG.
Import QU QcG QQ QrJ Qng QbBy QaE QazV QazW QbBw ProtectedGlobal Qbt Qap Qaz QbZ QbQ.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition restore_list:list(mlstring*N):=[(strlit "htab_set",QdVI.YLk);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match Ydp(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:Ydp(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=Eval vm_compute in 7+(4+restore_pass)*YbO.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbO.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(YkSJ++YkSH)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Yds F(listed restore_list).
Proof.
unfold restore_list;refine(YkSL _ _ _ _ _ _ _ set_declared(QdVI.YUT F)).
refine(YkSL _ _ _ _ _ _ _ del_declared(YF9 _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed Ydp YhwW YaN.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YEG,s)=(r,t) ->r<>Some TimeOut ->source_work YE YEG s=Some k ->k<=4+(4+restore_pass)*YB2 s.
Proof.
intros M E Good W;refine(Yn7 YE journal_guard journal_body(fun st n=>mapped st/\n=YB2 st)restore_pass _(YB2 s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(Yeg _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YB2 st).
{ destruct(Yaps st v Guard Nz)as(snap&len&S&L&Less);unfold YB2,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiD journal_body eq_refl(dec_clock st)u _ Run).
+exists(YB2 u);split;[exact(Yapt(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YB2 s.
Proof.
intros M E Good W;change(evaluate(Seq YEG(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YE(Seq YEG(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W;destruct(evaluate(YEG,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaR in W;destruct(YaB YE YEG s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YB2 s);lia.
- rewrite<-YaR in W;destruct(YaB YE YEG s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YB2 s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbO ->YB2 s<=YbO.
Proof. intros N Le;unfold YB2;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->YbY QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(YeZc before initial Decl)as(Count&Cap).
destruct(YeZX start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfHA start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfH2 start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:Yjy(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
Print capped_restore_price.
End QdXZ.
Module QdXa.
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
Import QU QZ Qab QaM QaX QaP Qau QaCn ProtectedGlobal Qap Qaz.
Import QN QT QQ QJ Qe4 Qfy Qgf.
Open Scope N_scope.
Import QN QT QQ QJ Qe4 Qfy QdIu QdJ4 QdJ5 Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 Qbf FrameIterationWork.
Import QU QQ ProtectedGlobal Qap Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QU QQ QN Qhl Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QZ QaP.
Import QbL QaM.
Import Qb4 Qnc QqJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QTf.
Import QdJC.
Definition YlBr:=(strlit "htab_set",QdVI.YLk)::(YkSJ++YkSH).
Lemma YlBs {F}:@Yds F(listed YlBr).
Proof.
unfold YlBr;refine(YkSL _ _ _ _ _ _ _ QdXZ.set_declared(QdVI.YUT F)).
exact YF9.
Qed.
Definition union_step:N:=Eval vm_compute in match Ydp(listed YlBr)YkTo with Some n=>n|None=>0 end.
Print union_step.
Lemma union_step_checked:Ydp(listed YlBr)YkTo=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition YlBt:N:=Eval vm_compute in 100+5*union_counted 3145727.
Print YlBt.
Theorem counted_union_work {F}(s:state 64 F)src count n:mapped s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb4.Ybr s Yw4(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))YkTo).
assert(Exact:Qb4.Ybr s Yw4(union_counted(YDx count))).
{ set(work:=YE loop+(YE loop+union_step)*YDx count).
replace(union_counted(YDx count))with(declaration_work Yw4(1+(work+2)))by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YDx count+2)))=14+(4+union_step)*YDx count);lia).
apply(YT2 Yw4 s(1+(work+2)));intros cap A.
pose proof(YtB _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGr loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Yeg F _ YF9(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaap entry(strlit "i")(strlit "cap")YkTo count union_step eq_refl eq_refl eq_refl(@Yeg F _ YlBs _ _ union_step_checked)M);unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(YkTx count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
End QdXa.
Module QdXb.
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
Import QT QN QU Qnc QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDu Qdx QaO QbAF Qeg QUd.
Import Parameters.
Import QnJ Qau QcM QbZ QJ.
Open Scope N_scope.
Import QdJw Qbf QcW QcG QdL5 QdL0 QTf.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBd.
Theorem scan_credit {F} root(start s:state 64 F)count rate:Yka8 root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yd8 rate s union_scan(QdXa.union_step+4+60798*YDx count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBd).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeQ count-YeQ i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 QdXa.union_step _ _ _(YDx count)s A M H _).
- apply YrG;[vm_compute;reflexivity|].
intros x r t k _;exact(@Yeg F _ QdXa.YlBs _ _ QdXa.union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiD body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeQ i<YeQ count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiD body Falls _ _ _ B)|].
pose proof(Yhx index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO0 i 1(YeQ count)Lt ltac:(rewrite N.add_0_r;unfold YeQ;apply N.mod_lt;discriminate))as Step.
exists(YeQ count-YeQ(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdXb.
Module QdXc.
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
Import QT QN QU QZ Qnc QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAF Qeg QUd.
Import Parameters.
Import QnJ Qau QcM QbZ Qaz QJ.
Open Scope N_scope.
Import QdJw Qbf QdL5 QdJC QTf Qb4.
Import lemmas.
Import QdXb QqJ Qad.
Definition union_allowance n:=QdXa.union_step+14+60798*n+12*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->Yka8 Yw4 s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb4.Ybr s Yw4(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=QdXa.union_step+4+60798*n+12*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work Yw4(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=QdXa.union_step+14+60798*n+12*(1+w2n Yy));unfold work;lia).
apply(YT2 Yw4 s(1+(work+2)));intros cap A.
pose proof(YtB _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGr union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Yeg F _ YF9(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached Yw4 s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yd8 12 entry union_scan(QdXa.union_step+4+60798*YDx count)).
{ apply(scan_credit Yw4 s entry count 12 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTx count n Le Small).
destruct H as(low&Floor);pose proof(YkVM low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q0X Qau Qd6 QnE Ql0 Qa8 QQ QG QJ Qab Qac QU Qad Qae QT QN QaK QUd Qnx QnJ Qao Qeg.
Import QdL7.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial Yw4 s ->Ya s(strlit "src")(Yq src) ->Ya s(strlit "dst")(Yq dst) ->List.In src rows ->Yau src=Yau dst -> (forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaD s hp dst ->Ydd s hp owns(dst::rows) ->Yl s(Yq src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb4.Ybr s Yw4(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yq src)count n(path_mapped _ _ _ _ M R)_(Ykiv initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdXc.
Module QdXd.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ Qae QJ Qaf QQ QY QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qbl Qay QaT Qau Qhj QU QJ Qeg.
Import alignment.
Import Q0X QaK.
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
Import QN QT QU QQ QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qae Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import QaZ Qqz QZG QZg QaN3 Qnx Qj7 QRi QpS QbC QDN QOm Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QeL Qc5n Qb9O Qb9L Qb9M Qw1 QpS Qnx Qat3 QXO QdL4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Import SiteTracker QY Qaq QdXc QdL9 Qb4.
Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock s)) ->code s=Yi ->YhU s hp owns bs ts arr old others ->List.In off YSF ->YN(Yyn off)(strlit "htab_union_into")args ->QJ.entry_call s(strlit "htab_union_into")args union_code ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))union_code(union_allowance inner_limit).
Proof.
intros M Root C T Off(_& <-)En.
destruct(YkjE off Off)as(bspec&tspec&Ib&Ob&It&Ot&Wd&_).
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
destruct(Ybq s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(Y4B s _ bs off(Yq dst)Bs(conj Dd Sd)),(Y4B s _ ts off(Yq src)Ts(conj Ds Ss))in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Fen:Yj en=Yj s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yq dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yq src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaD en hp dst).
{ change(YaD(Yj en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydd en hp owns(dst::rows)).
{ apply(YUL s en hp owns _ Fen);exact(YeX3 s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yau src=Yau dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
destruct(Ykix s hp owns bs ts arr _ others src T Isrc)as(n&Cell&Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Ya en(strlit "src")(Yq src) ->Ya en(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaD s hp dst ->YhU s hp owns bs ts arr old(o1++dst::o2) ->Yl en(Yq src)24=panSem.Word n ->w2n n<=inner_limit ->Qb4.Ybr en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaD en hp dst)by(change(YaD(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydd en hp owns(dst::rows)).
{ apply(YUL s en hp owns _ Fen);exact(YeX3 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->YkjC q=true ->lreach merge_program x q c -> (exists off,List.In off YSF/\q=Yyn off/\ forall args ls rt,YN q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->Qb4.Ybr(set_locals ls(dec_clock c))union_code(union_allowance inner_limit)) \/exists y,reached merge_program x YtJ y/\YkjG owns bs ts arr others y/\lreach YtJ y q c.
Proof.
intros M At T N L.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkjD(YkjG owns bs ts arr others)initial(YkjH initial owns bs ts arr others M)YtJ YSF x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QdXd.
Module QdXe.
Import QaX QaCn.
Import Qe4 Qfy QVt QdJ5 Qgf QbY QdJ4 QdJ6 Qi2.
Import ProtectedGlobal Qaz QbZ.
Import Qawm Qa8 Qau QaK Qbi QT QU QQ QN Qhl Qab QaT QJ Qat Qawn QIz Qeg Qawp.
Import SiteTracker.
Import Qawk Qit QaP.
Import Qor.
Import QG QbL QaM Qb4 Qti QuA QAt QD7 Q2f Qbq QhQ QfY.
Import Qa4 Qao FrameIterationWork QaH QaR.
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
Import Qab QaM QaX QaP Qau QaCn.
Import QN QT QJ Qe4 Qfy QVt QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 FrameIterationWork QG.
Import QU QQ ProtectedGlobal Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qawm Qa8 Qau QaK Qbi QT QU QQ QN Qhl Qab QaT QJ Qat.
Import Qawn QIz Qeg Qawp.
Import SiteTracker.
Import Permutation.
Import Qawk.
Import lemmas.
Import Qit QaP.
Import Qor.
Import QG QbL QaM.
Import Qb4.
  Import Qasa.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qau QJ QQ QbY Qab Qiz QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 Qat QaT Qau QU QJ Qeg.
Import alignment.
Import QaK.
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
Import QN QT QU QQ QaP Qh5 Qeg QJ QmM QG Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7.
Import Qat Qj7 QRi Qa8 Qau QaT QaX QJ.
Import Qsj QeL Qb9L Qb9M Qb9K Qawp QXO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL QdL9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXc QdXd.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf2q owns bs ts arr o b key src(Yj u2) ->evaluate(miss_arm,u2)=(None,w2) ->forall locals2 dw,mapped initial ->reached QG.entry_call initial union_code(set_locals locals2(dec_clock w2)) ->FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->FLOOKUP locals2(strlit "src")=Some(ValWord src) ->Qb4.Ybr(set_locals locals2(dec_clock w2))union_code(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YQj,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf2t x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf39 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcI x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YC in Cw;lia. }
destruct(YX0 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybi x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGQ in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf38 w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YG1 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:YhN w1(Yq rb)(n2w 20*n2w 8)%w Q).
{ apply(YVQ w1 _ _ P Q);[|apply(Y4e x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysp x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiE w1(Yq qt)key)by(apply(YeGN x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YDw w1 rb)by exact(YYB x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf37 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
set(old':=pre++YdP rb new::post).
assert(ReadyD:YaD fs stop dst).
{ apply(Ysp w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Ykix fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n&Cell&Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdXe.
Module QdXf.
Import QaX QaCn.
Import Qe4 Qfy QVt QdJ5 Qgf QbY QdJ4 QdJ6 Qi2.
Import ProtectedGlobal Qaz QbZ.
Import Qa8 Qau QT QU QQ QN Qhl Qab QaT Qaq QJ Qeg Qawp Q5J.
Import SiteTracker.
Import Qawt Qaws Qit QZ QaP.
Import QbB.
Import QG QGI QbL QwA QaM Qb4 QaO QuA QAt QD7 Q2f Qbq QhQ QfY.
Import Qa4 Qao FrameIterationWork QaH QaR.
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
Import QGI QZ Qab QaM QaX QaP Qau Qaq QaCn.
Import QN QT QJ Qe4 Qfy QVt QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 FrameIterationWork QG.
Import QU QaO QQ ProtectedGlobal Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QU QQ QN Qhl Qab QaT Qaq QJ.
Import Qeg Qawp Q5J.
Import QwA SiteTracker.
Import Permutation.
Import Qawt Qaws.
Import lemmas.
Import Qit QZ QaP.
Import QbB.
Import QG QGI QbL QwA QaM.
Import Qb4 QaO.
  Import Qasa.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau QZ QJ QQ QbY Qab Qiz QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QcZ QaT Qau QU QJ Qeg.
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
Import QN QT QU QQ QcZ QaO QaP Qh5 Qeg QJ QmM QG Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7 QZ.
Import QwA Qj7 QRi Qa8 Qau QaT QaX QJ.
Import QeL Qawt Qaws Qb9L Qb9M Qb9K Qawp Qqf QXO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9H QZ QGI QwA QbL Q5J QdL9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXc QdXd QbB QdXe QdPE.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YJE owns bs ts arr o b(Yj s) ->lreach YRY s site c ->YN site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->Qb4.Ybr(set_locals ls(dec_clock c))union_code(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YRY in At.
destruct(QeL.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeGe s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeGg _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yj u0=Yj en)by exact(YCb(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9J.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2t x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2s x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf2r x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Y8c en ow Src)by exact(Yf2b x0 en ow Src Dm Mm Iv).
destruct(Yf2m en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeGc eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf2q owns bs ts arr o b key src(Yj u)).
{ destruct(Yf2t en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2u en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YGH in Reach.
destruct(QeL.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf2w u _ _ _(proj1 Mu)A)as(-> &bw' &key' &Lbw&Ek&Lt2&Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yj g0=Yj eg)by exact(Ywu eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YIh m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold Y5G in Rest.
destruct(QeL.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YI _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yj z2=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y1B by congruence;rewrite Y1B by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y1B by discriminate;rewrite Yf30;reflexivity. }
clearbody z2.
destruct(QeL.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(Ykt0 _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(QeL.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YI _ _ _ _ Br M2)as Mw.
destruct(Yf2x w2 _ _ _(proj1 Mw)Into)as(_&dw&sw&Ldw&Es&Ld&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybf(strlit "s")(If YJw miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.
intros Mi Ren.
change(evaluate(If YJw miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YJw=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YJw;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(YcZ _ _ _ _ Br)as(zv&EvalZ& ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as<-.
assert(Edw:dw=val)by(rewrite Yf30 in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>Yq q1)in Ov.
destruct(YX0 x0 h owns bs ts arr old others bw Tx Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Values:YpS x0 bw P).
{ pose proof(Yf2n x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:YpS eg bw P)by(apply(Yf2y x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YLR eg g0 _ Run2)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YNR eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q&Iq&Aq2&Bq&Rq2) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(Ykix x0 h owns bs ts arr old others qs Tx Iqs)as(n&Cell&Le).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite<-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st)in*end.
assert(Fx0:Yj en2=Yj x0)by(change(Yj z2=Yj x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(inner_credit initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq2 Tx _ Le).
+unfold Ya;rewrite Aqs;exact Lsrc.
+unfold Ya;rewrite Aq2;exact Ld.
+change(Yl(Yj en2) (Yq qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdXf.
Module QdXg.
Import QaX QaCn.
Import Qe4 Qfy QvS Qy4 QwR QVt QXI QdJ5 Qgf QbY QdJ4 QdJ6 Qi2.
Import ProtectedGlobal QbZ.
Import Qa8 Qau QT QQ QN Qhl Qab QaT QJ Qaf QY Qeg Qawp.
Import SiteTracker.
Import Qit QaP.
Import Qac.
Import QG QbL QaM Qti QuA QAt QD7 Q2f Qbq QhQ QfY.
Import Qa4 Qao FrameIterationWork QaH QaR.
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
Import Qaf Qab QaM QaX QaP Qau QaCn Qac.
Import QN QT QJ Qe4 Qfy QvS Qy4 QwR QVt QXI QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 QY FrameIterationWork QG.
Import QQ ProtectedGlobal QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QQ QN Qhl Qab QaT QJ Qaf QY.
Import Qeg Qawp.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import Qac.
Import QG QbL QaM.
  Import Qasa Qll.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau QJ Qaf QQ Qac QY QbY Qab Qiz QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QaT Qau QJ Qeg.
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
Import QN QT QQ QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7.
Import QaZ Qj7 Qa8 Qau QaT QaX QJ.
Import QeL QdL3 Qb9I Qc5m Qb9O Qb9L Qb9M Qb9K Qw1 QpS Qawp QXO QdL4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9N QbL QdL9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXc QdXd QdXf QdPE.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->YTv x hp old others Src bs ts bw ow ->YbY merge_program x union_code(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Ykj7 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkjB x u L)|].
assert(Ns:YkjC site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En Root)|].
destruct(Ykt4 initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(Yyn off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(Ykiz _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Ykt3 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb9N.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(reached_trans _ _ _ _ _ _ Ry(reached_trans _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YJ _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 Ykt5)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YJE owns bs ts arr o b(Yj st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Ytz _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhUl merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf33 initial owns bs ts arr _ _ M(Qb9M.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)) (dec_clock a)z r(reached_trans _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf2h e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf2h e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(Ykiu _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(reached_trans _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
*rewrite(Yf2h e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf2h e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End QdXg.
Module QdXh.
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
Import QU Qab QaM QaX QaP Qau QaCn ProtectedGlobal Qap Qaz.
Import QN QT QQ QJ Qe4 Qfy Qgf QvS Qy4 QwR QXI.
Open Scope N_scope.
Import QN QT QQ QJ Qe4 Qfy QvS Qy4 QwR QXI QdIu QdJ4 QdJ5 Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 Qbf FrameIterationWork.
Import QU QQ QdIn ProtectedGlobal Qap Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QU QQ QN Qhl Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import QbL QaM.
Import Qb4 QqJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkSJ++YkSH)).
Import QmF Qasa QTf Qll.
Open Scope N_scope.
Import QdL4.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
  Definition merge_callee(x:N)(f:mlstring):option N:=if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else if decide(f=strlit "htab_set")then Some 6349299548827 else None.
Definition merge_step:N:=7605162226600.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->f<>strlit "htab_set" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N S;destruct(decide _)as[E|_];[contradiction|].
do 3(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]).
destruct(decide _)as[E|_];[contradiction|discriminate].
Qed.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:YbY merge_program s Yw4 n ->@YhX F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=Yw4).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yw4,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;exact Sites.
- destruct(decide(f=strlit "htab_set"))as[->|S].
+vm_compute in D;injection D as<- <- <-.
change(Some 6349299548827=Some k)in P;injection P as<-.
exact(Ydy _ _ _ _(QdVI.YUT F)).
+exact(Ydy _ _ _ _(YF9 _ _ _ _ _ D(merge_listing f k _ P N S))).
Qed.
Lemma price_round:YbY merge_program s Yw4 n ->YbY merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YM0 merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:YbY merge_program s Yw4 n ->outer_entries s M ->YbY merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:Qb4.Ybr u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in*.
assert(Exact:Qb4.Ybr u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YE(While merge_guard merge_round)+(YE(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTy;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTy;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGr _ finish _ 2 x Mx);[|exact(@Yeg F _ YF9 finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye5h c)Le)].
refine(@Ye5i F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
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
assert(S3:YE(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->YbY merge_program s Yw4 n ->outer_entries s M ->Qb4.Ybr s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YRW;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(price_stage M Sites Outer). }
pose proof(YM0 merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in*;lia.
Qed.
End Budget.
End QdXh.
Module QdXi.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qe4 Qfy QcK QcL Qgf QvS Qy4 QwR QVt QXI.
Open Scope N_scope.
Import Qaz Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qa8 QaP Qab Qxb Qiz QzM QaM QbM Qac QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QY QW2 QNr QL1 Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi QVt Q5h QdL4 QdPE QdPJ.
Open Scope N_scope.
Import QdWt QdWs QdTa QdTb QdPK Qfy.
Import finite_map.
Import mlstring.
Import QdWv QXO Qac.
Import words.
Import QdXg QdXc QdXh QdPz QcL Qdk QeT QdPR.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y34.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YlBu:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma YlBv:priced_merge(union_allowance inner_limit)inner_limit=YlBu.
Proof. vm_compute;reflexivity. Qed.
Theorem YlBw:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->Qb4.Ybr s merge_program YlBu).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(system_merge_seeded Ycw YeF))).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&Fc&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(merge_union_credits _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(Ykt6 _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_&Outer).
rewrite<-YlBv.
exact(priced_merge_work s(union_allowance inner_limit)inner_limit(path_mapped _ _ _ _ M Site)Un Outer).
Qed.
Definition YlBx:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvI sys ->YbY YvI sys merge_program YlBu).
Theorem YlBy:YlBx.
Proof.
refine(Ybk _ _ _ YlBw).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print YlBu.
End QdXi.
Module QdXj.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT QkC QaEx Qh5 Qab Qaw QcE Qb7 Qfy QvS Qy4 QwR QXI.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QcL Qdk QdIm QfO.
Import string.
Import QSV QdIs QdIt Qgf QdJ4.
Import QsC QcM QfH QdIu Qs1 Qpi QdJh.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJj QdWa.
Local Opaque QdWa.receipt_extra YmB YRN.
Import QdPR QdJj QdSU QdPQ QdXB.
  Lemma YlBz(C n:N):Yx9 C(Yh guestFn_process_general_purpose_requests)n ->phase_ok Requests(n+C*251658241).
Proof.
intros S;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)S)).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkVO _ _ _ _ _ Sys u r z j At Mu(YkZE _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(YlBe _ u M B U P At));lia.
Qed.
Lemma YlC0(C n:N):Yx9 C(Yh guestFn_process_unchecked_system_transaction)n ->phase_ok SystemCall(n+C*251658241).
Proof.
intros S;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)S)).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkVO _ _ _ _ _ Sys u r z j At Mu(YkuK _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(YlBd _ u M B U P At));lia.
Qed.
End QdXj.
Module QdXk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa1C Qa0Z QgE Qa0X QaB Qa18 Qa6 Qa1D.
  Definition due(mode:N):N:=if mode=? 1 then 875 else 221.
Definition pending(mode:N):N:=if mode=? 1 then 875 else if mode=? 2 then 1096 else 0.
Definition balance(bytes:N)fs mode:=242*bytes+439*chain_work fs+pending mode+221.
Lemma reserved_push p q floor fs f:floor<=q ->q+88<=p ->balance(q-floor) (f::fs)2+875<=balance(p-floor)fs 1.
Proof. unfold balance;cbn[chain_work];destruct f;cbn[Ya9x];change(pending 2)with 1096;change(pending 1)with 875;lia. Qed.
Theorem reserved_iteration {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybx root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybx root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\ balance(w2n sp'-w2n fp)fs' mode+875<=balance(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHb _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold balance;change(pending 1)with 875;change(pending 0)with 0;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|apply reserved_push;assumption]]]]].
Qed.
End QdXk.
Module QdXl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QrZ QtJ Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1 Qa1B Qa1A Qa19 Qa1C QaO Qa6.
  Corollary paid_list_node {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ (YaHR t out next fp sp top fs \/exists f,w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next/\ YaHM t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaHP s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)as[Br|(u&final&Frame&Mu&A&Src&Size&G&Mem&Pair)].
- exists(Yab(Yab hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);split;[cbn beta iota|exact Br]];destruct O as(_&Heap&_);change(w2n hp<=2952790016)in Heap;pose proof(YaHT hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1;pose proof(YaHT(Yab hp(n2w 272))176 ltac:(change(w2n(Yab hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room&Pu&Ou&_&High).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YF0 _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yab hp(n2w 32)))).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YaHS u final(Yab hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)as(next&Rise& [Leaf|Ext]).
+exists next;split;[clear -Rise Room;lia|left];unfold YaHR,YaI in*;rewrite G,Mem;exact Leaf.
+exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame;split;[cbn beta iota;clear -Rise Room;lia|]];exact(YaHO final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
Definition paid_step_result {F} (t:state 64 F)out next fp sp top fs(hp:word 64) := (out=YaHX/\ YaI t next fp sp/\ YbA next fp sp/\ witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n next)) \/YaHR t out next fp sp top fs \/exists f,w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next/\ YaHM t out next fp sp fs top f.
Theorem paid_step_state {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG5 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:QtJ.framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHV _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YF0 _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YaHY _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(paid_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next&Rise&Result).
exists next;split;[exact Rise|right];exact Result.
Qed.
Corollary paid_step_call {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out:lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaI s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(paid_step_state _ _ hp fp sp top fs p n out)in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdXl.
Module QdXm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z QgE Qa0X QaB Qa18 Qa6 Qa1D QdXl QdXk.
Definition due(mode:N):N:=if mode=? 1 then 306 else 130.
Definition charge {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 306 else if mode=? 0 then if bool_decide(Ya t YeS(n2w 2))then 1 else 130 else 130.
Lemma YlC1 {F}(t:state 64 F):charge 0 t<=130.
Proof. unfold charge;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 306 else if mode=? 2 then 436 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>437*(15-i)+130 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=16*bytes+stack_due fs+pending mode+130.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+306<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 436;change(pending 1)with 306;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybx root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybx root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\ tally(residual hp')fs' mode+306<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 306;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdXm.
Module QdXn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa1C Qa0Z QgE Qa0X QaB Qa18 Qa6 Qa1D.
  Definition due {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 545 else if mode=? 0 then if bool_decide(Ya t YeS(n2w 2))then 1 else 171 else 171.
Lemma YlC2 {F}(t:state 64 F):due 0 t<=171.
Proof. unfold due;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 545 else if mode=? 2 then 716 else 0.
Definition balance(bytes:N)fs mode:=134*bytes+239*chain_work fs+pending mode+171.
Lemma reserved_push p q floor fs f:floor<=q ->q+88<=p ->balance(q-floor) (f::fs)2+545<=balance(p-floor)fs 1.
Proof. unfold balance;cbn[chain_work];destruct f;cbn[Ya9x];change(pending 2)with 716;change(pending 1)with 545;lia. Qed.
Theorem reserved_iteration {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybx root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybx root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\ balance(w2n sp'-w2n fp)fs' mode+545<=balance(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHb _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold balance;change(pending 1)with 545;change(pending 0)with 0;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|apply reserved_push;assumption]]]]].
Qed.
End QdXn.
Module QdXo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8u Q9h.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E QgE Qa0X Qa19 QfR Qa1J QdXn QdXk QdXm.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaI s hp fp sp/\ rank=16*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysi s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysi s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank+QdXm.charge 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFv s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHt s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 436.
assert(Z:QdXm.charge 0 t=1)by(unfold QdXm.charge;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(QdXm.YlC1 t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHp in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysi s hp fp sp root fs mode ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank+QdXm.charge mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoQ in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(QdXm.charge 2 t)with 130;change(pending 2)with 436;try change(pending 1)with 306;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(16*residual hp);split;[unfold tally;match goal with|- context[QdXm.charge 0 ?u]=>pose proof(QdXm.YlC1 u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG3 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHj s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yab hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yab hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[QdXm.charge 0 ?u]=>pose proof(QdXm.YlC1 u)end;lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split].
Qed.
End QdXo.
Module QdXp.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaO QQ Qap Qaz QbZ Qs1 Qbf.
Open Scope N_scope.
Local Opaque evaluate source_work.
  Fixpoint changed_quote key env(p:prog 64):option N:=if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YE p)) (changed_quote key env b) |Seq a b=>if framed key a then match Ydp env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j)) |_,_=>None end else Ydp env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YE p+N.max i j) |_,_=>None end|_=>Ydp env p end.
Lemma YlC3 {F} key env: @Yds F env ->forall p n,changed_quote key env p=Some n ->forall(s t:state 64 F)k,mapped s ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key<>FLOOKUP(locals s)key ->source_work YE p s=Some k ->k<=n.
Proof.
intros Prices;fix IH 1;intros p n Q s t k M E D W.
replace(changed_quote key env p)with(if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YE p)) (changed_quote key env b) |Seq a b=>if framed key a then match Ydp env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j))|_,_=>None end else Ydp env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YE p+N.max i j)|_,_=>None end|_=>Ydp env p end)in Q by(destruct p;reflexivity).
destruct(framed key p)eqn:Fr.
{ exfalso;apply D;exact(Ybf key p Fr s t None E Logic.I). }
destruct p;try exact(Yeg _ Prices _ _ Q s None t k M E ltac:(discriminate)W).
- destruct(changed_quote key env p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try discriminate E.
rewrite<-YaR in W.
match type of W with context[source_work _ _ ?u] =>destruct(YaB YE p u)as[j J];rewrite J in W;destruct(evaluate(p,u))as[r z]eqn:B;injection E as -> <-;assert(L:j<=a)by(refine(IH _ _ A u z j M B _ J);intro Same;apply D;eapply(Ya7U key m s z);[exact Same|];intros Diff;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)end.
injection W as<-;lia.
- destruct(framed key p1)eqn:Left;[|exact(Yeg _ Prices _ _ Q s None t k M E ltac:(discriminate)W)].
destruct(Ydp env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W.
destruct(evaluate(p1,s))as[[r|]u]eqn:L;[discriminate E|].
rewrite<-?YaR in W.
destruct(YaB YE p1 s)as[i I],(YaB YE p2 u)as[j J].
rewrite I,J in W;injection W as<-.
pose proof(Yeg _ Prices _ _ A s None u i M L ltac:(discriminate)I).
rewrite<-(Ybf key p1 Left s u None L Logic.I)in D.
pose proof(IH _ _ B u t j(YI _ _ _ _ L M)E D J).
change(1+(i+j)<=1+(a+b));lia.
- destruct(changed_quote key env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W.
destruct(eval s e)as[[[v]|xs|nm xs]|];try discriminate E.
destruct(negb _);rewrite<-YaR in W;match type of E with evaluate(?q,_)=_=>destruct(YaB YE q s)as[j J];rewrite J in W;first[pose proof(IH _ _ A s t j M E D J)|pose proof(IH _ _ B s t j M E D J)]end;injection W as<-;lia.
Qed.
End QdXp.
Module QdXq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1D QgE Qa0X QfR Qap Qaz Qbf.
Import QdXp QbZ.
Definition other:=match snd Yiy with If _ _ b=>b|_=>panLang.Skip end.
Definition get2:=match other with If _ a _=>a|_=>panLang.Skip end.
Definition get0:=match other with If _ _ a=>a|_=>panLang.Skip end.
Definition cheap:=changed_quote YeS(fun _=>None)get0.
Lemma YlC4:cheap=Some 88.
Proof. vm_compute;reflexivity. Qed.
Lemma YlC5 {F} (s t:state 64 F)i a b j:Ya s YeS(n2w 0) -> (n2w 0:word 64)<>n2w i ->evaluate(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w i)))a b,s)=(None,t) ->source_work YE(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w i)))a b)s=Some j ->exists k,evaluate(b,s)=(None,t) /\source_work YE b s=Some k/\j=4+k.
Proof.
intros M Diff E W.
assert(G:eval s(Cmp Equal(Var Local YeS)(panLang.Const(n2w i)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(n2w 0=(n2w i:word 64)))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
rewrite(Ym8 _ _ _ _ G)in E.
destruct(YaB YE b s)as[k K].
exists k;split;[exact E|split;[exact K|]].
rewrite YaR in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaR in K;rewrite K in W;change(Some(4+k)=Some j)in W;congruence.
Qed.
Lemma YlC6 {F}(s t:state 64 F)j:Ya s YeS(n2w 0) ->Ya t YeS(n2w 2) ->mapped s ->evaluate(snd Yiy,s)=(None,t) ->source_work YE(snd Yiy)s=Some j ->j<=96.
Proof.
intros S T Map E W.
destruct(YlC5 s t 1 YaHc other j S ltac:(discriminate)E W)as[k[A[B ->]]].
destruct(YlC5 s t 2 get2 get0 k S ltac:(discriminate)A B)as[h[L[R ->]]].
assert(P:@Yds F(fun _=>None))by(intros f ps p sh n Eq;intros;discriminate).
assert(D:FLOOKUP(locals t)YeS<>FLOOKUP(locals s)YeS)by(rewrite S,T;discriminate).
pose proof(YlC3 YeS _ P get0 88 YlC4 s t h Map L D R);lia.
Qed.
End QdXq.
Module QdXr.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QdX QhP.
Import Qmg Qxt Qa0F QsI QqJ QbQ Qbf Qmv Qs1 QdIk QdIj.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=340.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=440.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YrK p ->YDV len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=80+30*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(YeY(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YrK p ->YDV len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Yb7 F YE(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(Ypu F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb4.Ybr F).
  Lemma set_price m f n:@Yds F(YaN m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb7 F YE p n) -> @Yds F(YaN(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaN in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Yds F(YaN walk_table).
Proof. apply set_price;[exact(YWz 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=573.
Example walk_step_checked:match Ydp(YaN walk_table) (snd Yo2)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Yb7 F YE(snd Yo2)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(Ydp(YaN walk_table) (snd Yo2))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Yeg _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
Lemma handled_call_args dst tag key h f args price handler(s:state 64 F):mapped s -> (forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->Ybr(set_locals ls(dec_clock s))p price) -> @Yb7 F YE h handler ->Ybr s(panLang.Call(Some(dst,Some(tag,(key,h))))f args) (YE(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;pose proof(paid vs body ls ret eq_refl L res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local key v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>destruct(YaB YE h entry)as[z H];rewrite H in W;pose proof(catch entry _ _ _ mid E good H)end. injection W as<-;lia.
Qed.
Lemma bound_call_args key sh f args tail a b(s:state 64 F):mapped s -> (forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->Ybr(set_locals ls(dec_clock s))p a) -> (forall v(u:state 64 F),mapped u ->Ybr(set_var key v(set_locals(locals s)u))tail b) ->Ybr s(DecCall key sh f args tail) (YE(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;pose proof(call vs body ls ret eq_refl L res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaB YE tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont _ u mid o final z T good H)end.
injection W as<-;lia.
Qed.
Lemma validate_lookup:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma walker_lookup:FLOOKUP Yi(strlit "_rlp_validate_items_body")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_body f(vs:list(panSem.v 64))p ls ret ps q sh:lookup_code Yi f vs=Some(p,(ls,ret)) ->FLOOKUP Yi f=Some(ps,(q,sh)) ->p=q/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof. intros L D;unfold lookup_code in L;rewrite D in L;match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _;split;reflexivity|discriminate L]end. Qed.
Definition validate_steps size:N:=674+1154*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykw(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykw(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YE(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YE c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(Yeg(YaN Y8R)YaKk(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGr p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work walk_step _ p len walk_step_price);[exact Mu|reflexivity|reflexivity].
*apply(Yeg(YaN Y8R)YaKk(YaKj(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(Yeg(YaN Y8R)YaKk _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YE in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykw(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply YhsU.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|exact(Hr _ _ _ I)].
Qed.
  Definition total_base:N:=470.
Definition total_rate:N:=1154.
Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykw(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrK p ->1<=w2n t ->w2n t<=w2n len ->k<=total_base+total_rate*Ykw(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Lemma total_lookup:FLOOKUP Yi(strlit "rlp_item_total")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykw(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
Lemma el_values(a b c:panSem.v 64):EL 0[a;b;c]=a/\EL 1[a;b;c]=b/\EL 2[a;b;c]=c.
Proof. repeat split. Qed.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_span(p len h b:word 64):YDV len h b ->w2n(h+b)%w=w2n h+w2n b/\1<=w2n h+w2n b/\w2n h+w2n b<=w2n len/\ Ykw(w2n(p+h)%w)0(w2n b)<=Ykw(w2n p)0(w2n h+w2n b) /\Ykw(w2n p)0(w2n h+w2n b)<=Ykw(w2n p)0(w2n len).
Proof.
intros[A B];pose proof(Ykd len);pose proof(Ykd p);split;[apply sum_value;lia|split;[lia|split;[exact B|split]]].
- eapply N.le_trans;[apply YkOG;unfold wrap in*;lia|apply Y2R;lia].
- apply Y2R;lia.
Qed.
Lemma YlC7(p len h b:word 64):YDV len h b ->YrK p ->0<w2n h ->Ykw(w2n(p+h)%w)0(w2n b)+1<=Ykw(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Pos;pose proof(Ykd len);pose proof(Ykd p).
pose proof(YkOG p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkO7 p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkO6(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(Y2R(w2n p) (w2n h) (w2n h+w2n b)1(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDV _ ?h ?b,In:YrK _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlC7 p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDV _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=1644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykw(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykw(w2n p)0(w2n len) ->k<=count_steps(Ykw(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykw(w2n p)0(w2n o) /\a<=20+count_rate*Ykw(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrK(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykw(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykw(w2n p)0(w2n o)+1<=Ykw(w2n p)0(w2n o+w2n t) /\ Ykw(w2n p)0(w2n o)+Ykw(w2n(p+o)%w)0(w2n t)<=Ykw(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkO7 p o B);pose proof(YkOG p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkO6(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2R(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(Yhvs c(n2w 1))as S1;rewrite Y1W in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(YeY(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2R(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrK _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2R(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkOG p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkO6(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdXr.
Module QdXs.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP.
Import Qmg Qxt Qs1 QdIj.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->YrK p ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YrK p ->YDV len h b ->(f=n2w 0 \/0<w2n h) ->(k<=100 \/ (2<=w2n h/\ YrK(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=30+20*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(YeY(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;[lia|assumption]].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YrK p ->YDV len h b ->(f=n2w 0 \/0<w2n h) ->(k<=100 \/ (2<=w2n h/\ YrK(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|first[left;reflexivity|right;numbers;lia]|].
all:first[left;lia|right;split;[numbers;lia|rewrite ?(proj1 WORD_ADD_0)in*;assumption]].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
End Reads.
End QdXs.
Module QdXt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa0N.
Import panSem panProps.
Import Qo3 QT QN.
Import QaB QQ Qa0N Qbt Qap Qaz QbZ Qbf.
Import QsC Qa0P Qa0Q.
Import list.
Import QdX QhP Qs1 QdIj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import extra.
Import QdXs QbQ Qmg.
Lemma YlC8 {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YE(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YE body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YE q(set_var name val(set_locals(locals s)mid))=Some j/\ t=YcU s final name/\ k=YE(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as -> <-.
destruct(YaB YE body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(YaB YE q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma YlC9 {F} (s u:state 64 F) (p len:word 64)pc ls sh h b f k:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(YYn h b f)),u) ->source_work YE pc(set_locals ls(dec_clock s))=Some k ->YrK p/\ (k<=100 \/ (2<=w2n h/\ YrK(p+n2w 1)%w)).
Proof.
intros M L E W;unfold lookup_code in L;rewrite QdXs.header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
assert(Keep:forall(x y z:word 64)j, (j<=100 \/ (2<=w2n x/\ YrK(p+n2w 1)%w)) ->YYn x y z=YYn h b f ->j<=100 \/ (2<=w2n h/\ YrK(p+n2w 1)%w)).
{ intros x y z j D Eq;injection Eq as ->_ _;exact D. }
destruct(QdXs.header_ok F _ _ _ QdXs.header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun v _ j=>YrK p/\ (v=YYn h b f ->j<=100 \/ (2<=w2n h/\ YrK(p+n2w 1)%w)))M(YEl F _)eq_refl eq_refl(conj(fun _ _=>I) (fun x y z _ _ _ B _ _ D=>conj B(Keep x y z _ D)))_ _ k E ltac:(discriminate)W)as(w&_&B&D);exact(conj B(D eq_refl)).
Qed.
Definition suffix:=Dec(strlit "payload")One Ya8s(Dec(strlit "after")One Ya8t Ya8c).
Lemma YlCA F:@Yb7 F YE suffix 145.
Proof.
assert(Q:exists n,Ydp(YaN(affine_prices 0))suffix=Some n/\ n<=145)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros s r t k M E G W;exact(N.le_trans _ _ _(Yeg _(YWz 0)_ _ Q s r t k M E G W)A).
Qed.
End QdXt.
Module QdXu.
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
Import QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QhP.
Import Qmg Qa0F Qs1 QdIj.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXr.
Section Early.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition YlCB:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=> ~YrK p/\ (forall k,k<=25 ->kx k) |_=>False end.
Theorem early_ok:spec_ok(strlit "rlp_item_header")YlCB.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _(header_table_ok F)header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Bad&Hx).
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;repeat first[contradiction|exact I|progress intros|progress values|shifts|unknown|open_step|progress unfold fails|match goal with|- _/\ _=>split end];unfold after in*;try solve[apply Hx;lia|contradiction].
all:try(intros;apply Hx;lia).
all:tests;numbers;try solve[contradiction|apply Hx;lia|lia].
Qed.
End Early.
Import QaN Qa0R Qa0Q.
Lemma no_byte {F}(s t:state 64 F)pos finish k r:mapped s ->Ya s(strlit "pos")pos ->Ya s(strlit "end")finish ->pos<>finish -> ~YrK pos ->evaluate(snd Yo2,s)=(r,t) ->r<>Some TimeOut ->source_work YE(snd Yo2)s=Some k ->k<=43.
Proof.
intros M P E Ne Bad Run OK W.
set(l:=[(strlit "pos",ValWord pos);(strlit "end",ValWord finish)]).
assert(I:env_is s l).
{ intros x v u;unfold l;cbn[assoc];unfold Ya in P,E.
destruct(Ydr x(strlit "pos"))as[->|D];[congruence|].
destruct(Ydr x(strlit "end"))as[->|D'];congruence. }
set(T:=[(strlit "rlp_item_header",YlCB)]).
assert(Valid:@specs_ok F T)by(apply specs_cons;[exact(early_ok F)|apply specs_nil]).
set(B:=fun j:N=>j<=43).
assert(G:forall w,goes T 10(snd Yo2)l w 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)).
{ intro w;unfold T,l,B;rewrite Ya8x,Ya8u;unfold local_word.
open_step.
walk.
all:unfold YlCB,after in*;tests;try assumption;try lia.
- contradiction.
- split;[exact Bad|intros;lia]. }
pose proof(@goes_sound F T 10 Valid _ s l _ 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)M I(YEl F _) (G _)r t k Run OK W)as Cost.
destruct r as[[]|];cbn[outcome]in Cost;try contradiction;try exact Cost;first[destruct Cost as(? &_&Z);exact Z|destruct Cost as(? & ? &_&_&Z);exact Z].
Qed.
End QdXu.
Module QdXv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qxt Qa0N Qa0K QU QAa Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qo3 QU QT QN.
Import QaN QaB QAa QQ Qa0O Qa0N Qxt Qa0F QcZ Qaj Qbt Qap Qaz QbZ Qbf Qa0K.
Import QsC Qa0H Qa0P Qa0Q Qa0R QeR Qmv Qb4.
Import list.
Import QdX Qs1 QdIj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdXt.
  Definition walk_rank base limit pos(ends:list(word 64)):=87+350*Ykw(w2n base) (Ymj base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Ytd s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YrK pos ->Ymj base pos<x ->x<=limit ->1+Ykw(w2n base)x limit<=Ykw(w2n base) (Ymj base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkO7 base(pos-base)%w B)as S0;fold(Ymj base pos)in S0.
pose proof(YkO6(w2n base) (Ymj base pos) (Ymj base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(Y2R(w2n base)x limit(Ymj base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ytd s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya76,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya78 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Ytd;subst t.
assert(Hfloor:Ya79 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ytd s base limit pos finish top floor ends ->pos=finish ->evaluate(Ya7D,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3s _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Ytd;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Ytd s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YYn h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YDV(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8c,s)=(None,t) ->exists pos' finish' top' floor' ends',Ytd t base limit pos' finish' top' floor' ends' /\ Ymj base pos+w2n h<=Ymj base pos' /\ Ymj base pos<Ymj base pos' /\ Ymj base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5d _ _ _ _ _ _ _ stack)as U.
destruct(Ya5f _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5c _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8c)in E;cbn[Ya8c evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y7g,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMo _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YDV in fit;repeat split;lia].
unfold Ytd,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y7g,s)=(None,t))in E.
destruct(Ya8b s t base limit pos finish top floor ends _ _ M ltac:(unfold Ytd;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YDV in fit;destruct tagged as[T|T];[contradiction|];repeat split;lia.
Qed.
Lemma YlCC base pos limit x:YrK pos ->YrK(pos+n2w 1)%w ->Ymj base pos+2<=x ->x<=limit ->x<wrap ->2+Ykw(w2n base)x limit<=Ykw(w2n base) (Ymj base pos)limit.
Proof.
intros P Q L U R.
assert(E:Ymj base(pos+n2w 1)%w=Ymj base pos+1).
{ unfold Ymj in*;replace(pos+n2w 1-base)%w with((pos-base)+n2w 1)%w by stack_removeProof.wring.
apply YRn;lia. }
pose proof(read_moves base pos limit(Ymj base(pos+n2w 1)%w)P ltac:(lia)ltac:(lia)).
pose proof(read_moves base(pos+n2w 1)%w limit x Q ltac:(lia)U);lia.
Qed.
Theorem consume_walks {F} (s t:state 64 F)k base limit pos finish top floor ends:mapped s ->Ytd s base limit pos finish top floor ends ->evaluate(Ya8r,s)=(None,t) ->source_work YE Ya8r s=Some k ->k<=429 ->exists n,n+k+8<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E K Max;rewrite Ya8u in E,K.
destruct(YlC8 _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&ret&z&u&i&j&Args&Look&B&W&U&T& -> &Eq).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8R _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
destruct(YlC9 s z pos(finish-pos)%w _ _ _ _ _ _ _ M Look B W)as(Read&Guard).
assert(Tail:j<=145)by(exact(YlCA F(set_var(strlit "h") (YYn h len flag) (set_locals(locals s)z))_ _ _(YI _ _ _ _ B(M:mapped(set_locals ls(dec_clock s))))U ltac:(discriminate)T)).
change(k=5+i+j)in Eq.
pose proof(Ya8q _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YYn h len flag) (set_locals(locals s)z))in*.
destruct(YdW _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8s local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdW _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Ytd s3 base limit pos finish top floor ends).
{ unfold Ytd,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya79 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Header&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split.
{ unfold walk_rank;destruct Guard as[Short|(Long&Second)].
- pose proof(read_moves base pos limit _ Read Moves Room);lia.
- pose proof(YlCC base pos limit(Ymj base pos')Read Second ltac:(lia)Room(Ykd(pos'-base)%w));lia. }
right.
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7G;[repeat split;discriminate|]);exact post.
Qed.
Import QaR.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaB charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(YaB charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdXu.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Ytd s base limit pos pos top floor ends ->evaluate(snd Yo2,s)=(r,t) ->r<>Some TimeOut ->source_work YE(snd Yo2)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8x,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8x,YaR in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Ya7D,s)=(r,t))in Run.
change(YiK 4(work_layer YE(source_work YE)Ya7D s)=Some k)in W.
rewrite<-YaR in W.
destruct(YaB YE Ya7D s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Ydp((fun _=>None))Ya7D=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(Yeg(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb7 F YE(snd Yo2)433 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst Yo2) (snd Yo2),s)=(r,t) ->r<>Some TimeOut ->source_work YE(While(fst Yo2) (snd Yo2))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YE(fst Yo2) (snd Yo2) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YE(While(fst Yo2) (snd Yo2)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya90 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YrK pos))as[In|Bad].
+assert(L:Ymj base pos<Ymj base finish).
{ assert(N:Ymj base pos<>Ymj base finish).
{ unfold Ymj;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5d _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8w(snd Yo2)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Ytd(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8x,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*rewrite Ya8x,YaR in H;cbn[work_layer eval local_word]in H.
rewrite P,End in H;cbn[ValWord word_cmp]in H;rewrite Z in H.
change(YiK 4(work_layer YE(source_work YE)Ya8r cur)=Some h)in H.
rewrite<-YaR in H.
destruct(YaB YE Ya8r cur)as[j J].
rewrite J in H;change(Some(4+j)=Some h)in H;assert(Pay:h=4+j)by congruence.
destruct(consume_walks cur u j base limit pos finish top floor ends Mc Rd B J ltac:(lia))as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(87+350*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb7 F YE(snd Yo2)433 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybr s(Yh guestFn__rlp_validate_items_body) (walk_cost 433(Ykw(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9R in E,W.
unfold walk_cost;set(size:=Ykw(w2n p0)0(w2n len0)).
replace(17+(87+350*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(87+350*size))))))by(change(2+(2+(4+(2+(7+(87+350*size)))))=17+(87+350*size));lia).
eapply Ypt;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Ypt _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YBt _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=Ymj base(base+len)%w).
assert(off:Ymj base base=0)by(unfold Ymj;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Ytd,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaR in Work;cbn[work_layer]in Work.
set(loop:=While(fst Yo2) (snd Yo2))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaB YE loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=87+350*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,Ymj;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaR in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(87+350*size)) ||change(1+(q+2)<=7+(87+350*size));nia.
Qed.
End QdXv.
Module QdXw.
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
Import Qb4 QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP.
Import Qmg Qxt Qa0F QbQ Qbf Qs1 QdIj.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YrK p ->YDV len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=30+20*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(YeY(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YrK p ->YDV len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Yb7 F YE(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(Ypu F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb4.Ybr F).
  Lemma set_price m f n:@Yds F(YaN m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb7 F YE p n) -> @Yds F(YaN(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaN in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Yds F(YaN walk_table).
Proof. apply set_price;[exact(YWz 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=433.
Example walk_step_checked:match Ydp(YaN walk_table) (snd Yo2)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Yb7 F YE(snd Yo2)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(Ydp(YaN walk_table) (snd Yo2))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Yeg _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Lists.
End QdXw.
Module QdXx.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QhP.
Import Qmg Qxt QsI QqJ QbQ Qbf Qmv Qs1 QdIk QdIj.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXr QdXv QdXw.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb4.Ybr F).
Definition validate_steps size:N:=184+350*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykw(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykw(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YE(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YE c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(Yeg(YaN Y8R)YaKk(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGr p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(Yeg(YaN Y8R)YaKk(YaKj(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(Yeg(YaN Y8R)YaKk _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YE in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykw(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply YhsU.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=350.
Definition total_table:specs:=[(strlit "rlp_item_header",QdXs.header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykw(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(QdXs.header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykw(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrK p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*Ykw(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma YlCD(p len h b:word 64):YDV len h b ->YrK p ->YrK(p+n2w 1)%w ->2<=w2n h ->Ykw(w2n(p+h)%w)0(w2n b)+2<=Ykw(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Next Pos;pose proof(Ykd len);pose proof(Ykd p).
pose proof(YkOG p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkO7 p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkO7 p(n2w 1)Next)as Second;change(w2n(n2w 1:word 64))with 1 in Second;change(1+1)with 2 in Second.
pose proof(YkO6(w2n p)1 2(w2n h+w2n b)ltac:(lia)ltac:(lia)).
pose proof(YkO6(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(Y2R(w2n p) (w2n h) (w2n h+w2n b)2(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see;unfold QdXs.header_spec;see.
all:unfold after,QdXs.header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDV _ ?h ?b,In:YrK _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlC7 p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDV _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YrK _,Fit:YDV _ ?h ?b|- _=>pose proof(YkO7 p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(Y2R(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:match goal with D:_<=100 \/ (2<=w2n ?h/\ YrK _),Fit:YDV _ _ ?b,In:YrK ?addr|- _=>destruct D as[D|[Long Next]];[|pose proof(YlCD addr len h b Fit In Next Long)]end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=370.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykw(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykw(w2n p)0(w2n len) ->k<=count_steps(Ykw(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykw(w2n p)0(w2n o) /\a<=20+count_rate*Ykw(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrK(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykw(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykw(w2n p)0(w2n o)+1<=Ykw(w2n p)0(w2n o+w2n t) /\ Ykw(w2n p)0(w2n o)+Ykw(w2n(p+o)%w)0(w2n t)<=Ykw(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkO7 p o B);pose proof(YkOG p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkO6(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2R(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(Yhvs c(n2w 1))as S1;rewrite Y1W in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(YeY(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2R(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrK _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2R(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkOG p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkO6(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdXx.
Module QdXy.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg QbQ Qbf Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCh:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfg room_cost).
Proof.
apply(YuX F _ _ _ _ _ alloc_lookup);pose proof YiCh as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWz 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfg room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yg9.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykw(w2n p)0(w2n len)) ->k<=count_steps Yg9.
Proof. pose proof(YkO5(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem item_price:@Yb7 F YE(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb7 F YE(Yh guestFn_rlp_list_count) (count_steps Yg9).
Proof.
refine(Ypu F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yg9 in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(YeY(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Yds F(YaN decode_table).
Proof.
apply set_price;[exact(YWz 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydp(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb7 F YE(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydp _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Yeg _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yg9,item_cost,decode_cost).
End QdXy.
Module QdXz.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg QbQ Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=300.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCh:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfg room_cost).
Proof.
apply(YuX F _ _ _ _ _ alloc_lookup);pose proof YiCh as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWz 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfg room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yg9.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykw(w2n p)0(w2n len)) ->k<=count_steps Yg9.
Proof. pose proof(YkO5(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem item_price:@Yb7 F YE(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps Yg9+400*Yg9.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps Yg9+400*w2n i.
Theorem slices_price:@Yb7 F YE(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=Ykw _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yg9)by(eapply N.le_trans;[exact Sz|apply YkO5;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(YeY(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdXz.
Module QdY0.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdXz Qad QcJM.
Lemma slice_cap(p n e:word 64):w2n(Yab p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=Yg9 ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(Yhvt _ D)as[L U];unfold Yg9 in N.
unfold YOr,Ycp in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yab in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)YhxP);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(YhxQ F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Definition slices_cost:N:=1000+count_steps Yg9+400*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yab arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps Yg9+400*w2n i.
Theorem slices_price:@Yb7 F YE(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold YhxP in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=Ykw _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yg9)by(eapply N.le_trans;[exact Sz|apply YkO5;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(YeY(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End QdY0.
Module QdY1.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5Y Qva Qa3J Qa5Z Qa5X Qbf Qar QT QN QQ Qap QfR Qa0X Qbt QJ QdIm.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpn QdXr QdXx QdXw QdIj Qs1.
Definition quick_read:=QdIm.capped_prices|+ (strlit "rlp_item",QdXz.item_cost) |+ (strlit "rlp_list_count",count_steps Yg9) |+ (strlit "rlp_list_to_slices",QdY0.slices_cost) |+ (strlit "rlp_decode_fully",QdXy.decode_cost).
Definition capped_prices:=List.fold_left YkOH YkOI quick_read.
Lemma capped_prices_sound F:@Yds F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkOK;unfold quick_read.
refine(Ylu _ _ _ _ _ _ _ _(QdXy.decode_price F)).
refine(Ylu _ _ _ _ _ _ _ _(QdY0.slices_price F)).
refine(Ylu _ _ _ _ _ _ _ _(QdXy.count_price F)).
refine(Ylu _ _ _ _ _ _(QdIm.capped_prices_sound F)_(QdXz.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Ydp(YaN capped_prices) (snd Yiy)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Ydp(YaN capped_prices) (snd Yiy)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat6(YaN capped_prices) (Y2m(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat6(YaN capped_prices) (Y2m(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y2m decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y19 F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb7 F YE(snd Yiy)decoder_row)by exact(Yeg _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y8A F(strlit "_decode_witness_node") (Y2m(decoder_from_row decoder_row))).
{ apply(Yat5 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat3 F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yafj _ _ _(capped_prices_sound F) (Yafr _ _ _(capped_prices_sound F)Node)Yafb _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbY root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdY1.
Module QdY2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z QgE Qa0X QaB Qa6 Qa1D QdKT.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+8*(Ya9x f+2)<=w2n next ->YoQ(residual next) (f::fs)2<YoQ(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold YoQ,residual;cbn[chain_work];lia.
Qed.
Theorem YlCE {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybx root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybx root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ (mode=2 \/mode=0) /\ YoQ(residual hp')fs' mode<YoQ(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;reflexivity.
- unfold YoQ,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;reflexivity|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdY2.
Module QdY3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1D QgE Qa0X QfR Qbt Qap Qaz Qbf QbQ QcM.
Import QdIm QdY1 QbZ.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeS with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeS)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd Yiy with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=Eval vm_compute in match Ydp(YaN capped_prices)other with Some k=>k|None=>0 end.
Print other_price.
Lemma other_quote:Ydp(YaN capped_prices)other=Some other_price.
Proof. vm_compute;reflexivity. Qed.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeS w ->w<>n2w 1 ->mapped s ->evaluate(snd Yiy,s)=(None,t) ->source_work YE(snd Yiy)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yiy,s)=evaluate(other,s))by(apply Ym8;exact G).
rewrite A in E.
destruct(YaB YE other s)as[k K].
assert(B:@Yb7 F YE other other_price)by exact(Yeg _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YE(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))YaHc other)s=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaR in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdY3.
Module QdY4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z QgE Qa0X QaB Qa18 Qa6 Qa1D QdXl QdXk.
Definition due(mode:N):N:=if mode=? 1 then 545 else 171.
Definition pending(mode:N):N:=if mode=? 1 then 545 else if mode=? 2 then 716 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>717*(15-i)+171 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=26*bytes+stack_due fs+pending mode+171.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+545<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 716;change(pending 1)with 545;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybx root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybx root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\ tally(residual hp')fs' mode+545<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 545;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdY4.
Module QdY5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8u Q9h.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E QgE Qa0X Qa19 QfR Qa1J QdXn QdXk QdY4.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaI s hp fp sp/\ rank=26*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysi s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysi s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank+QdXn.due 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFv s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHt s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 716.
assert(Z:QdXn.due 0 t=1)by(unfold QdXn.due;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(QdXn.YlC2 t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHp in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysi s hp fp sp root fs mode ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank+QdXn.due mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoQ in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(QdXn.due 2 t)with 171;change(pending 2)with 716;try change(pending 1)with 545;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(26*residual hp);split;[unfold tally;match goal with|- context[QdXn.due 0 ?u]=>pose proof(QdXn.YlC2 u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG3 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHj s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yab hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yab hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[QdXn.due 0 ?u]=>pose proof(QdXn.YlC2 u)end;lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split].
Qed.
End QdY5.
Module QdY6.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qmg Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz.
Definition string_item:spec:=fun _ _ kx kr=> (forall k,k<=item_cost ->kx k) /\ (forall v w' k,k<=1000 ->kr v w' k) /\ (forall p n t w' k,k<=item_cost ->kr(panSem.RStruct[ValWord(n2w 1);p;n;t])w' k).
Lemma item_decl:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem string_ok F:@spec_ok F(strlit "rlp_item")string_item.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl).
intros vs w kx kr L(Fail&Short&Long).
destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end.
all:try solve[first[apply Fail|apply Long|apply Short];unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
End QdY6.
Module QdY7.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg QbQ Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz QdY6 QdTl QdY1.
Definition pair_piece:prog 64:=match Yh guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ q _)_))))))=>q|_=>Skip end.
Definition fee f:=match YaN capped_prices(strlit f)with Some n=>n|None=>0 end.
Definition nib:=Eval vm_compute in fee "compact_to_nibbles".
Definition leaf:=Eval vm_compute in fee "node_new_leaf".
Definition scratch:=Eval vm_compute in fee "scratch_alloc".
Print nib. Print leaf. Print scratch.
Definition charges:specs:=[(strlit "rlp_item",string_item);(strlit "mpt_fail",fails 10); (strlit "compact_to_nibbles",Yfg nib);(strlit "node_new_leaf",Yfg leaf);(strlit "scratch_alloc",Yfg scratch)].
Theorem charges_ok F:@specs_ok F charges.
Proof.
apply specs_cons;[exact(string_ok F)|apply specs_cons;[exact(mpt_fail_ok F)|]].
assert(Dcompact_to_nibbles:exists ps sh,FLOOKUP Yi(strlit "compact_to_nibbles")=Some(ps,(Yh guestFn_compact_to_nibbles,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dcompact_to_nibbles as(pscompact_to_nibbles&shcompact_to_nibbles&Dcompact_to_nibbles).
apply specs_cons;[refine(YuX F _ _ _ _ _ Dcompact_to_nibbles(capped_prices_sound F _ _ _ _ _ Dcompact_to_nibbles _));vm_compute;reflexivity|].
assert(Dnode_new_leaf:exists ps sh,FLOOKUP Yi(strlit "node_new_leaf")=Some(ps,(Yh guestFn_node_new_leaf,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dnode_new_leaf as(psnode_new_leaf&shnode_new_leaf&Dnode_new_leaf).
apply specs_cons;[refine(YuX F _ _ _ _ _ Dnode_new_leaf(capped_prices_sound F _ _ _ _ _ Dnode_new_leaf _));vm_compute;reflexivity|].
assert(Dscratch_alloc:exists ps sh,FLOOKUP Yi(strlit "scratch_alloc")=Some(ps,(Yh guestFn_scratch_alloc,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dscratch_alloc as(psscratch_alloc&shscratch_alloc&Dscratch_alloc).
apply specs_cons;[refine(YuX F _ _ _ _ _ Dscratch_alloc(capped_prices_sound F _ _ _ _ _ Dscratch_alloc _));vm_compute;reflexivity|].
apply specs_nil.
Qed.
Definition pair_fee:=item_cost+nib+leaf+scratch+10000.
Ltac field_case:=match goal with|-context[EL ?i ?xs]=>is_var xs;destruct(EL i xs)as[[?]|?|? ?]end.
Theorem pair_budget F:@Yb7 F YE pair_piece pair_fee.
Proof.
refine(Ypu F charges 40 _[]_(charges_ok F)_).
intros vs w L;destruct vs;[|discriminate].
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Yfg,priced|field_case].
all:unfold after,pair_fee in*;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;lia|intro Bad;vm_compute in Bad;discriminate].
Qed.
End QdY7.
Module QdY8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QbR QT QN QQ.
Open Scope N_scope.
Import Qbf QmF.
Definition clean(r:option(panSem.result 64)):=match r with None|Some(panSem.Return _)=>True|_=>False end.
Definition YlCF {F} p n:=forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->clean r ->source_work YE p s=Some k ->k<=n.
Section Paths.
Context {F:Type}.
Variable marks:prog 64->option N.
Definition loop(_:exp 64)(_:prog 64):option N:=None.
Definition YlCG(xs:list(prog 64*N)):=forall p n,In(p,n)xs -> @YlCF F p n.
Lemma separate a b:YlCG(a++b)->YlCG a/\ YlCG b.
Proof. unfold YlCG;intro H;split;intros;apply H;apply in_or_app;auto. Qed.
Variable callee:mlstring->option N.
Lemma YlCH p:region_quote marks loop callee p=match marks p with Some n=>Some n|None=>YiK(YE p) (match p with|Dec _ _ _ b=>region_quote marks loop callee b|Seq a b=>YnW(region_quote marks loop callee a) (region_quote marks loop callee b) |If _ a b=>Yyj N.max(region_quote marks loop callee a) (region_quote marks loop callee b) |DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>YnW(callee f) (region_quote marks loop callee b) |panLang.Call _ f _=>callee f|While g b=>loop g b|_=>Some 0 end)end.
Proof. destruct p;reflexivity. Qed.
Lemma YlCI p:marked_regions marks p=match marks p with Some n=>[(p,n)]|None=>match p with|Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>marked_regions marks b|_=>[]end end.
Proof. destruct p;reflexivity. Qed.
Local Opaque Yi evaluate source_work.
Lemma YlCJ: @Yds F callee ->forall p n,YlCG(marked_regions marks p) ->region_quote marks loop callee p=Some n ->@YlCF F p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
assert(Nt:r<>Some TimeOut)by(destruct r as[[]|];simpl in good;congruence).
rewrite YlCH in Q;rewrite YlCI in checked.
destruct(marks p)as[v|]eqn:Mark.
{ injection Q as<-;exact(checked p v(or_introl eq_refl)s r t k M E good W). }
pose proof W as full. rewrite YaR in W. destruct p;cbn beta iota in Q,checked;cbn[work_layer]in W;try solve[rewrite Q in W;injection W as<-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(region_quote marks loop callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as<-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;lia].
rewrite<-YaR in W. match type of W with context[source_work _ _ ?entry] =>destruct(YaB YE p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as<-;lia.
- destruct(separate _ _ checked)as[left right]. destruct(region_quote marks loop callee p1)as[a|]eqn:A,(region_quote marks loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as<-;change(1+j<=1+(a+b));lia.
+destruct(YaB YE p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L I J).
pose proof(IH _ _ right B u _ _ _(YI _ _ _ _ L M)E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
- destruct(separate _ _ checked)as[left right]. destruct(region_quote marks loop callee p1)as[a|]eqn:A,(region_quote marks loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-YaR in W;match type of E with evaluate(?q,_)=_=>destruct(YaB YE q s)as[j J];rewrite J in W;first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;injection W as<-;lia.
- destruct(loop e p)as[a|]eqn:P;[|discriminate Q].
injection Q as<-;discriminate P.
- unfold YgT in W. destruct(callee m)as[a|]eqn:A;destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(region_quote marks loop callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia];destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local var v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>destruct(YaB YE h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(region_quote marks loop callee p)as[b|]eqn:B;try discriminate Q.
injection Q as<-. unfold YgT in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ p ?entry] =>destruct(YaB YE p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as<-;lia.
Qed.
End Paths.
End QdY8.
Module QdY9.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qmg QbQ Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz QdY6 QdY1 QdY7 QdY8 QmF.
  Definition YlCK:=nib+leaf+scratch+10000.
Lemma YlCL w:goes charges 40 pair_piece[]w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ k=>k<=YlCK) (fun _ _ k=>k<=YlCK).
Proof.
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Yfg,priced|field_case].
all:unfold after,YlCK in*;try exact I;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;exact I|intro Bad;vm_compute in Bad;discriminate].
Qed.
Lemma YlCM F:@YlCF F pair_piece YlCK.
Proof.
intros s r t k M E G W.
assert(Nt:r<>Some TimeOut)by(intros ->;exact G).
pose proof(goes_sound charges 40(charges_ok F)pair_piece s[]_ 0 _ _ _ _ M(YhsF s) (YEl F s) (YlCL _)r t k E Nt W)as Out.
rewrite N.add_0_l in Out.
destruct r as[[]|];try contradiction;cbn[outcome]in Out;first[destruct Out as(? &_&H);exact H|destruct Out as(? & ? &_&_&H);exact H].
Qed.
Definition YlCN(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some YlCK else None|_=>None end.
Definition YlCO:N:=Eval vm_compute in match region_quote YlCN loop(YaN QdY1.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print YlCO.
Theorem YlCP F:@YlCF F(Yh guestFn__decode_step)YlCO.
Proof.
apply(YlCJ YlCN _(QdY1.capped_prices_sound F)).
- assert(E:marked_regions YlCN(Yh guestFn__decode_step)=[(pair_piece,YlCK)])by(vm_compute;reflexivity).
rewrite E;intros q n[Eq|[]];injection Eq as<- <-;apply YlCM.
- vm_compute;reflexivity.
Qed.
End QdY9.
Module QdYA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1D QgE Qa0X QfR Qbt Qap Qaz Qbf QbQ QcM QdXq QdY3.
Import QdIm QdY1 QbZ.
Import extra.
Import QdY9 QdXr.
Lemma YlCQ {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YE(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YE body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YE q(set_var name val(set_locals(locals s)mid))=Some j/\ k=YE(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as ->_.
destruct(YaB YE body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(YaB YE q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma YlCR {F}(s t:state 64 F)j:Ya s YeS(n2w 1) ->mapped s ->evaluate(snd Yiy,s)=(None,t) ->source_work YE(snd Yiy)s=Some j ->j<=30500000000000.
Proof.
intros M Map E W.
rewrite(YaHd _ M)in E.
destruct(YaB YE YaHc s)as[k K].
assert(J:j=4+k).
{ change(source_work YE(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))YaHc other)s=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite(branch_guard _ _ _ _ M)in W.
rewrite YaR in K;change(YiK 4(work_layer YE(source_work YE)YaHc s)=Some j)in W.
rewrite K in W;injection W;auto. }
destruct(YlCQ _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&v&u&z&i&h&L&R&I&T&H&B).
rewrite(proj1 Map)in L.
destruct(table_body _ _ _ _ _[(strlit "db",One);(strlit "p",One);(strlit "n",One)] (Yh guestFn__decode_step) (Comb[One;One])L ltac:(vm_compute;reflexivity))as[->_].
pose proof(YlCP F(set_locals ls(dec_clock s))_ _ _ Map R ltac:(exact Logic.I)I)as Cost.
assert(End:@Yb7 F YE decode_tail 1000).
{ assert(Q:exists n,Ydp(YaN capped_prices)decode_tail=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros a r c k' P Run G X;exact(N.le_trans _ _ _(Yeg _(capped_prices_sound F)_ _ Q a r c k' P Run G X)A). }
pose proof(YI _ _ _ _ R(Map:mapped(set_locals ls(dec_clock s))))as U.
pose proof(End(set_var(strlit "d")v(set_locals(locals s)u))_ _ _ U T ltac:(discriminate)H)as Tail.
change(k=YE YaHc+i+h)in B.
assert(S:YE YaHc<=100)by(vm_compute;discriminate).
assert(C:YlCO<=30400000000000)by(vm_compute;discriminate).
lia.
Qed.
End QdYA.
Module QdYB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1D QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz Qbf QdKV QdKU QdKW QcM Qc6 QdXn QdXq QdY3.
Import QdXk QdXm QdXo QdIm QdY1 QdY2 QbZ QdYA.
Definition YlCS(mode:N):N:=if mode=? 1 then 420 else 130.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeS w ->w<>n2w 1 ->mapped s ->evaluate(snd Yiy,s)=(res,t) ->res<>Some TimeOut ->source_work YE(snd Yiy)s=Some j ->j<=12900000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yiy,s)=evaluate(other,s))by(apply Ym8;exact G).
rewrite A in E.
destruct(YaB YE other s)as[k K].
assert(B:@Yb7 F YE other other_price)by exact(Yeg _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YE(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))YaHc other)s=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaR in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdXk QdXm QdXo.
Lemma scan_floor:floor_ok(snd Yiy)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb7 F YE(snd Yiy)price.
Hypothesis Fits:price<=41900000000000/\ 1600000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+16)/16.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Yvq s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YE witness_scan s=Some k ->k+owed C r t<=YE witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Yke7 C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(Yew _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YE witness_scan<=100000000000*YlCS mode).
{ assert(S:YE witness_scan<=100)by(vm_compute;discriminate).
unfold YlCS;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Yvq z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:YlCS mode<=pending mode+130)by(unfold YlCS,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(YlCS mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHv _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YE witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YE witness_scan<=100000000000*QdXm.charge mode u).
{ unfold QdXm.charge;unfold YlCS in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlCR(dec_clock z)u j Md Map Body J).
assert(Small:YE witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeS(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlC6(dec_clock z)u j Md U Map Body J).
assert(Small:YE witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YE witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+16))16 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(QdXm.charge mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdYB.
Module QdYC.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX Qmg QbQ Qs1 QdIj QdXr QdXx QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz QdY6 QdY7 QmF QJ QdIm QdY1.
Definition at_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some pair_fee else None|_=>None end.
Definition no_loop(_:exp 64)(_:prog 64):option N:=None.
Definition step_fee:N:=Eval vm_compute in match region_quote at_pair no_loop(YaN QdY1.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print step_fee.
Lemma step_checked:region_quote at_pair no_loop(YaN QdY1.capped_prices) (Yh guestFn__decode_step)=Some step_fee/\ marked_regions at_pair(Yh guestFn__decode_step)=[(pair_piece,pair_fee)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem step_work F:@Yb7 F YE(Yh guestFn__decode_step)step_fee.
Proof.
destruct step_checked as(Q&Mark).
intros s r t k M.
refine(Y2t at_pair no_loop(YaN QdY1.capped_prices) (fun _(_:state 64 F)=>True) (fun _=>true)_ _ _ _ _ _ Q s r t k I M).
- intros;exact I.
- intros f ps b sh n D P u v w j _;exact(QdY1.capped_prices_sound F _ _ _ _ _ D P u v w j).
- apply YRW;intros q n In;rewrite Mark in In;destruct In as[Eq|[]];injection Eq as<- <-.
intros u v w j _;exact(pair_budget F u v w j).
- vm_compute;repeat split.
Qed.
End QdYC.
Module QdYD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz Qbf QbQ QdKV QdKU QcM Qc6.
Import panProps.
Import QdXk QdXm QdXo QdYB QbZ.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yd8 C(set_var key v s)q n) ->Yd8 C s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed C o z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yd8 C s p a ->Yd8 C s(Seq p(panLang.Return e)) (1+(a+YE(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YE(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YE(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YE(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIm QdY1 QdYC Qpn.
Definition pair_table:=QdY1.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Yds F(YaN pair_table).
Proof.
unfold pair_table;refine(Ylu _ _ _ _ _ _(QdY1.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Ydp(YaN pair_table)(snd Yiy)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Ydp(YaN pair_table)(snd Yiy)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=1600000000000.
Definition body_allowance C:=YE witness_scan+28*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaI s hp fp sp ->YbA hp fp sp ->Yd8 C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb7 F YE(snd Yiy)decoder_row)by exact(Yeg _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=41900000000000/\ 1600000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yd8 C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yd8 C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yd8 _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysi;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybx(n2w 0) /\ Ya entry YeS(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Yvq s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 306 in L;nia.
- exact(fun R=>proj2(Yew witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YE ?p] =>let x:=eval vm_compute in(YE p)in change(YE p)with x end;lia.
Qed.
End QdYD.
Module QdYE.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcE Qaw Qb7.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qci Qar QcM QdYD QcK QcL Qdk.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Ybv C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yli scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdYE.
Module QdYF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR QbQ QcM.
Import panProps.
Import QbZ QfH QdIm QdYD.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdYE QcK QcL QJ QG.
Definition from_base:N:=50970446031453.
Definition decode_base:N:=50970446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",44800000000158);(strlit "_decode_witness_node_mpt",44800000000125); (core_name,44800000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Ycq witness_rate QG.entry_call(set_clock k s0) (Ybp funded_prices)).
Proof.
refine(Ybk _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(YkVy witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydy;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YzH.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdYF.
Module QdYG.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcE Qaw Qb7.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qci Qar QcM QdYD QcK QcL Qdk.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdYF QAB QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yd8 C s mpt_in from_base).
Proof.
intro Big;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yli mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QdYG.
Module QdYH.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ Qgb Qaf QiN Qbt Qp3 QQ Qap QnQ Qnj QbZ QbQ Qbf QlK QcL Qgf QdK4 QxM QdK9 QdKA QnU Qfb Qpn.
Open Scope N_scope.
Import Qx0.
Definition YNw:=walk_table|+ (strlit "memcpy",QdVE.copy).
Lemma YlCT F:@Yds F(YaN YNw).
Proof.
intros f ps p sh n Decl Lookup.
unfold YNw,YaN in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|Z].
- subst f;injection Lookup as<-;exact(QdVE.Y1f F ps p sh Decl).
- exact(Ykbg F _ _ _ _ _ Decl Lookup).
Qed.
Definition ref_price:N:=Eval vm_compute in match cell_body YNw(Yh guestFn_node_write_ref)with Some n=>n|None=>0 end.
Print ref_price.
Definition short_table:=YNw|+ (strlit "node_write_ref",ref_price).
Lemma YlCU:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlCV:cell_body YNw(Yh guestFn_node_write_ref)=Some ref_price.
Proof. vm_compute;reflexivity. Qed.
Lemma short_table_sound F:@Yds F(YaN short_table).
Proof.
exact(Ylu _ _ _ _ _ _(YlCT F)YlCU(Ykba F _ _ _(YlCT F)YlCV)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhA with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhA=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque short_table sharp_rows.
Theorem walk_row_work F:@Yb7 F YE YhA walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykba F _ _ _ _ B).
exact(Ylu _ _ _ _ _ _(short_table_sound F)finish_decl(Ykba F _ _ _(short_table_sound F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbGC.
Theorem sharp_walk_work {F} root(start:state 64 F):YbGG root start ->YbY root start(While Yix YhA)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yix YhA)st/\mapped st/\ ((~Yb0r Yix st/\j=0) \/exists ptr chain,Ykm st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbGD _ _ _ Layout);nia].
eapply(Yn7 YE Yix YhA inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0r Yix st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGD _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1k YhA eq_refl F _ _ Body).
- assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0r Yix u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGF;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbGC))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbGC))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbGC.
Theorem fill_covered:Yjy(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ykbc Ykbb));intros input ctxt s0 k(Env&Size).
refine(YVZ _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QdYH.
Module QdYI.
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
Import QU QT Qb4 Qap QQ QN QbR QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ QuK Qqo Qbr Qi2 Qe4 QCo QmF QmX Qpu Qb4.
Local Opaque root_lookup.
Import Qll Qev Qda Qcv QbI Qch Qav Qfe Qfj QJ Qe7 Qap Qbr Qhz QaR Qbw QmF Qad Qax QgB QmX Qpu.
Local Opaque root_lookup.
  Definition depth:N:=216200.
    Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(Yo8(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybr s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Yo8 gs<=n.
Lemma fits_other n gs key v:YaD4 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Yo8;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YsZ(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybr s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(Yps(fits(Yo8(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaB YE q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YE(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaR in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaB YE q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaB YE p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YE(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YE(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YE(While g body)+(YE(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaB YE body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(YaB YE(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg5 p)(excludes_site YmI YmR p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg5 p=true ->excludes_site YmI YmR p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/Yo8(globals s)=1+w2n Yy).
{ unfold Yo8;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yh2 p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Yo8 in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6w(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YsZ(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yeb _ _ _ _ _ _ _ _ YeA L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6x _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=Yo8(globals t)<=Yo8(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yps(fits(Yo8(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite YeA in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdX _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,Yo8;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yab p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n p));lia|].
destruct(N.ltb_spec(w2n Yy)(1+w2n Yy));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YI _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(Yqr _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YI _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Yo8(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:YhX root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>YiK(YE p)(heap_quote b) |DecCall _ _ f args b=>match bodies f with Some u=>YiK(YE p)(YnW(Some u)(heap_quote b))|None=>if grows f then YiK(YE p)(YnW(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>YiK 1(YnW(heap_quote a)(heap_quote b)) |If _ a b=>YiK(YE p)(Yyj N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YE p)else None|None=>None end else match bodies f with Some u=>Some(YE p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YM0 root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc; [|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
  Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:framed_stride i b=Some 1 ->L<2^63 -> (forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) -> (forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->paid C root start b row ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkLQ st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(YasX _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End QdYI.
Module QdYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Import panLang.
Import Qev Qa1 Qbw Qbr QQ QT QaB QJ Qi4 QaA.
Import Ast.
Import Q6r QpG Qpo Qa7q.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT Qa1 QU QaM QJ QaB QQ Qbr.
Import Parameters SourceSemantics.
Import Qi4 Qad Qax ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QaO Qa7x Qa7w Qa81 Q6r.
Import alignment.
Import Qa86 Qa7r QpG Qs4 Qqg QeZ QaP Qbw Qoa Q1e Qa8Y Qa87 Qar Qa8Z Qa82 QU.
Import SourceSemantics.
Import Qxs Qa8c Qa8f Qa8v Qa8n Qqg Qs4 QpG.
Import Qa8g QnU QrW.
Import Qa7r Qa8K Qa8o Qa8M Qa8x Qa90 Qaeu Qa8P Qa8L Qa7w Qpo Qa7q Q6r Qax Qev QdYI.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qhz.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbFT.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->evaluate(Y6p,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold YvT in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbFF(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(Yo8(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YI _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbFU in Run;pose proof(alloc_takes(strlit "buf")One YbFT buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbH3 entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcU s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=Ym1 n f.
Proof. unfold Ym1;destruct(YbHb n f)eqn:B;[lia|]. pose proof(YbHa n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->YoF s value vlen vf ->eval s(YiO 48)=Some(ValWord value) ->eval s(YiO 56)=Some(ValWord vlen) -> (forall a,YbI3 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=Ym1 clen cf+Ym1 vlen vf ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbIP _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbIP _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Ym1 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y2c frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (YS8 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Ym1 clen cf+w2n(YYU child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(Ym1 clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40(n2w(Ym1 clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Ym1 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[Yu5 evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YHU,entry)=(None,mid))in Ext.
assert(Fe:eval entry(YiO 48)=eval s(YiO 48))by(apply(YOA s entry node 48 Node Ne);reflexivity).
destruct(YbKS entry mid(Ym1 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y0s entry child=YYU child tag len)by(unfold Y0s,YbJc,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YHU=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YHU Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[Yu5 evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YI _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJp child tag len in let sz:=Y9D width 0 16 in mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Ym1 vlen vf+9<dimword 64 ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2c frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJs frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (forall i,i<16 ->YS8(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+Ym1 vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YvT(n2w 0)).
{ unfold entry,Ya,YvT;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[Yu5 evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[Yu5 evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YIo,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(YiO i)=eval s(YiO i))by(intro;apply(YOA s entry node i Node Ne);reflexivity).
pose proof(YbKH entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKI entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YIo eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YIo eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(YiO i)=eval s(YiO i))by(intro;apply(YOA s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YoF mid value vlen vf)by(apply(Y1z s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YI _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->YbIU s fr node ->evaluate(YyK,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbH8 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKW s fr node ->evaluate(YyK,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKV(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKU;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKd s fr node ->evaluate(YyK,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK5(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbK7 _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbK6 _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdOk root start ->mapped u ->reached root start YXM u ->Ykm u sp(fr::rest) ->evaluate(YyK,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]); [exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdYJ.
Module QdYK.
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
Import QT QU QN Qbb QaZ Qar QQ QgE.
Import alist.
Import QaB QJ QU QaZ Qgb Qaf QQ Qap Qaz Qnj QxN Qb4 QbZ Qbr QlK Qgf QdK4 QdK9 QnU Qfb.
Import panSem.
Import QN QU Qbr QQ QT QaB QlK Qph QJ Qap Qa7e Qaf QaM.
Import QnU Qa8P Qar.
Import panProps.
Import QgE Qao Qbb QaZ QlK Qdb Qa6 Qgb.
Import Parameters.
Import Qt4.
Import ProtectedGlobal QnU Qa2.
Import Qar Qx0 QdYH QdK9 Qa8P Qa8L Qtt Qa8O Qa7s Qph QxN Qaeu QaJH Qmv QdYI QdYJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition nd_e:exp 64:=match YhA with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match YhA with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:YhA=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq Yrf YXM)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table Yrf with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YKR with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table Yrf=Some scan_price/\cell_body walk_table YKR=Some push_price/\ arena_check grows Yrf=true/\arena_check grows YKR=true/\arena_check grows YcAR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YE YXM+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows YhA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price YhA Yrf nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Ybr(set_var k v s)q n) ->Ybr s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Ypt k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->Ybr s p b ->Ybr s(If e p q)(YE(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite YaR in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?YaR in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaB YE p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold YiK in K;cbn[option_map]in K;assert(Eq:k=YE(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIa root start.
Hypothesis Sites:YdOk root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start YhA s ->mapped s ->YZ s ->Ykm s sp(q::rest) ->evaluate(YhA,s)=(None,t) ->source_work YE YhA s=Some k ->exists next after,Ykm t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown YhA s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(YdW _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(YdW _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg4 _ _ _ Tag)as(kd& ->).
destruct(YdW _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdW _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya2 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry Ybx q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Ykm entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start YXM mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbIY entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YI _ _ _ _ Scan Me)as Mm.
pose proof(grown Yrf entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcU s _ _))with(room last)in Mono|-*.
destruct(YbIZ entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold YXM in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb74)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-   pose proof(YbIS mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbIb;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya2 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcAR fin last None G3(YI _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-   assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,Ykm last next(new::q::rest)).
{ destruct(YbG6 entry mid Yrf _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbN _ _(YbK _ 4)Yrf(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbGJ mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbIb;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:Ybr s YhA push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply YxV;[exact(fun r1 t1 k1 E1 N1 W1=>Ykba F _ _ _(Ykbg F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(Yrf,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold YXM;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>Ykba F _ _ _(Ykbg F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdYK.
Module QdYL.
Import QnU.
Import QgV QmJ.
Import Qaeu SiteTracker QT Qab QQ.
Import Qqm Qbq QaX Qa4 QaR Qcu QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qex Qa3 QaH.
Import QT QN QQ Qar Qa4 QaMt QJ QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qar QQ Qad.
Import alist.
Import QJ Qgb QiN QQ Qap QbR Qaz Qnj QbZ QlK Qgf QdK4 QdK9 QnU Qfb.
Import panSem.
Import Qad QN Qev QQ QT QlK QJ QiN Qap Qa7e QaM.
Import QnU Qa8P Qar Qo4.
Import panProps.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar Qx0 QdYH QdK9 Qa8P Qo4 Qaeu QdYK QfR Qvm QdYI.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rate:N:=10000000000000.
Local Opaque walk_table YhA.
Fixpoint straight(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Seq x y|If _ x y=>straight x&&straight y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|While _ b=>straight b|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBc _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st ->E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as<- _;exact I].
destruct(negb _);[|injection E as<- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as<- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+destruct out;try contradiction;injection E as<- _;exact I.
+pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight YhA=true/\straight(While Yix YhA)=true.
Proof. Local Transparent YhA. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YhA.
  Lemma arena_gap {F} (s u:state 64 F):YZ s ->YZ u ->room u+2<=room s ->room u+8<=room s.
Proof.
intros(p&f&g&(P&_)&_&L&_&_&_&A&_) (q&h&i&(Q&_)&_&U&_&_&_&B&_).
apply aligned_iff in A;apply aligned_iff in B.
change(w2n p mod 8=0)in A;change(w2n q mod 8=0)in B.
change(w2n p<=w2n Yy)in L;change(w2n q<=w2n Yy)in U.
unfold room,lift,Yo8;rewrite P,Q;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)L),(proj2(N.leb_le _ _)U).
rewrite(proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n p))), (proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n q))).
pose proof(N.div_mod(w2n p)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n q)8 ltac:(discriminate));lia.
Qed.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\True/\True.
Proof. split;[vm_compute;discriminate|split;exact Logic.I]. Qed.
Lemma loop_steps:YE(While Yix YhA)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yix.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIa root start.
Hypothesis Sites:YdOk root start.
Hypothesis Size:YbGG root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:Ykm s sp frames ->eval s Yix=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Yix.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Yix YvF eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:Ykm s sp[] ->eval s Yix=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Yix YvF eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Yix.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s sp frames ->evaluate(While Yix YhA,s)=(None,t) ->source_work YE(While Yix YhA)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yix)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhA,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaB YE YhA(dec_clock s))as[j J].
rewrite<-?YaR,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YhA P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykp]in W;destruct(YaB YE(While Yix YhA)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbHF(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHF(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YiK YnW Yyj]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
End Loop.
End QdYL.
Module QdYM.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT Qbf QbQ QdX Qfb QxI Qik Qga Qoe QmW Qlx Qn1 QbR QHD QhP Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe7 Qaz QbZ Qap QbR QT QN QdX QhP Qbf Qbt QBz QDJ Qs1 QEB QsA Qpi QrO QBT QNA Qvr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition field_low:YoJ:=Yl5J|+ (strlit "fn_mul",Yl57).
Lemma YlCW F:@Yds F(YaN field_low).
Proof.
refine(YwX _ _ _ _ _).
- unfold Yl5J;apply sink_sound;[exact(Ykf3 F)|apply List.Forall_app;exact(conj(Yl5I F)(YP8 F))].
- refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl58 F)].
Qed.
Definition YlCX:=sink sharp_rows 300 field_low(strlit "secp256k1_recover").
Definition YlCY:N:=Eval vm_compute in match YaN YlCX(strlit "secp256k1_recover")with Some n=>n|None=>0 end.
Lemma curve_checked:Ykea(YaN YlCX) "secp256k1_recover" YlCY=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem YlCZ F:@Yb7 F YE(Yh guestFn_secp256k1_recover)YlCY.
Proof.
refine(Ykeb YlCX "secp256k1_recover" _ _ _ ltac:(vm_compute;reflexivity)curve_checked).
unfold YlCX;apply sink_sound;[exact(YlCW F)|exact(YP8 F)].
Qed.
Print YlCY.
Definition YlCa:N:=sharp_steps 0.
Print YlCa. Eval vm_compute in YlCa.
Definition YlCb:N:=Eval vm_compute in YlCY+2*YlCa+30000.
Print YlCb.
Definition YlCc:specs:=[(strlit "u256_is_zero",Yfg 200);(strlit "u256_lt",Yfg 200);(strlit "u256_gt",Yfg 300); (strlit "heap_mark",Yfg 100);(strlit "alloc",Yfg 100);(strlit "heap_release",Yfg 100); (strlit "rlp_put_u256",priced(fun _=>Yhx7)(fun vs v=>written 1 41(YAL vs)v)); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end)YNd); (strlit "rlp_encode_word",priced(fun _=>380)(fun vs v=>written 1 9(YAL vs)v)); (strlit "rlp_list_header_len",priced(fun _=>128)(fun _=>YEP 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390)(fun vs v=>written 1 9(YAL vs)v)); (strlit "keccak256",priced sharp_price YkQv);(strlit "secp256k1_recover",Yfg YlCY); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied)].
Lemma YlCd F:@specs_ok F YlCc.
Proof.
unfold YlCc;apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 300 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply Yhx0|apply specs_cons;[apply YQi|apply specs_cons;[apply Yhx1|]]].
apply specs_cons;[apply Yhx8|apply specs_cons;[apply Yhwn|apply specs_cons;[apply Yhwj|]]].
apply specs_cons;[apply Yhwe|apply specs_cons;[apply Yhwk|apply specs_cons;[apply keccak_spec|]]].
apply specs_cons;[eapply(YuX F _ _ _ _ _);[look_up|exact(YlCZ F)]|].
apply specs_cons;[apply Y8m|apply specs_nil].
Qed.
End QdYM.
Module QdYN.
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
Import QaR Qe7 Qaz QbZ Qap QT QN QQ QdX QhP Qs1 QdIj.
Import IRBackCapDecoderItems QO8 Qab Qmg QdIm.
Import QdTk QdTl.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
  Definition YlCe(n:N):N:=match n with 0=>57|_=>Yl5A n end.
Definition YO6:N:=120.
Definition three_cells(w:world) (node node':word 64):Prop:=ordinaryDomain node/\ordinaryDomain(node+n2w 40)%w/\ordinaryDomain(node+n2w 48)%w/\ Ygw w node=n2w 2/\Ygw w(node+n2w 40)%w=n2w 0/\Ygw w(node+n2w 48)%w=node'.
Section Walk.
Variable F:Type.
Lemma YlCf n:n<>0 ->YlCe n=Yl5A n.
Proof. destruct n;[intro H;contradiction H;reflexivity|reflexivity]. Qed.
Theorem YlCg:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YlCe(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)Yhw6 eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
destruct(N.eq_dec(w2n n)0)as[Z|Nz].
2:{ rewrite(YlCf _ Nz)in*;apply Yhw5;intros;[apply Hx|apply Hr;[|exact I]];unfold Y33,Yhw2,Yhw3,Yl5A in*;lia. }
replace n with(n2w 0:word 64)in*by(rewrite<-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in*;change(YlCe 0)with 57 in*.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with|- goes _ _(While _ _) ?l _ ?c _ _ _ _=>apply(YeY(fun e _ k=>e=l/\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal(n2w 0) (n2w _)then _ else _)<>_|- _=>apply H;reflexivity end.
Qed.
Lemma YlCh:Ymw(fun _=>false) (Yh guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma memeq_reads s t r:code s=Yi ->evaluate(Yh guestFn_memeq,s)=(r,t) ->memory t=memory s/\globals t=@globals 64 F s.
Proof.
intros C E;split.
- exact(YCb(fun u:state 64 F=>memory u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ YlCh s t r C E).
- exact(YCb(fun u:state 64 F=>globals u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ YlCh s t r C E).
Qed.
Definition YlCi:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>(forall k,k<=YlCe(w2n n) ->kx k) /\forall v k,k<=YlCe(w2n n) ->kr v w k|_=>False end.
Theorem quiet_ok:@spec_ok F(strlit "memeq")YlCi.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
assert(B:body=Yh guestFn_memeq)by(rewrite Yhw6 in D;injection D as _<- _;reflexivity).
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as[Hx Hr].
pose proof(YlCg ps body sh D s w _(fun j=>j<=YlCe(w2n n)) (fun _ _ j=>j<=YlCe(w2n n))M W L Sh(conj(fun j Q=>Q) (fun _ _ j Q _=>Q))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx _ Q).
destruct Q as(w' &_&Q);exists w;split;[|exact(Hr _ _ Q)].
subst body;destruct(memeq_reads s t _(proj1 M)E)as[E1 E2];destruct W as[W1 W2];split;[rewrite E1;exact W1|intro x;rewrite E2;apply W2].
Qed.
Definition node_table:specs:=[(strlit "memeq",YlCi);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact quiet_ok|apply specs_cons;[exact(mpt_fail_ok F)|apply specs_nil]]. Qed.
Lemma YlCj n:YlCe n<=Yl5A n.
Proof. unfold YlCe,Yl5A;destruct n;lia. Qed.
  Lemma YlCk pos node nibs n w:w2n pos<=w2n n ->goes node_table 40 YAz(walking pos node nibs n)w 0(fun k=>k<=walk_round(w2n n)) (fun _ _ k=>k<=walk_round(w2n n)) (fun l _ k=>k<=walk_round(w2n n) /\ordinaryDomain node/\exists pos' node',l=walking pos' node' nibs n/\w2n pos'<=w2n n/\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos/\k<=YO6/\three_cells w node node')) (fun _ _ k=>k<=walk_round(w2n n)).
Proof.
intro Le;unfold YAz,walking;cbn[snd YaIE Yh guestFn_trie_walk panLang.body];open_step;unfold node_table,YlCi;look.
all:unfold after,walk_round in*;tests.
all:try match goal with K:_<=YlCe(w2n ?x) |- _=>assert(w2n x<=w2n n)by(first[match goal with Q:x=(_-_)%w|- _=>rewrite Q,sub_value by exact Le;lia end|match goal with Q:w2n x<=w2n(_-_)%w|- _=>rewrite sub_value in Q by exact Le;lia end]);idtac end.
all:try match goal with K:_<=YlCe ?x|- _=>pose proof(YlCj x);unfold Yl5A in*end.
all:try lia.
all:repeat match goal with H:context[(?a+n2w 0)%w] |- _=>rewrite(proj1 WORD_ADD_0)in H end;try assumption.
- match goal with Q:w2n ?x<=w2n(_-_)%w|- _=>rewrite sub_value in Q by exact Le end;pose proof(Ykd n).
eexists _,_;split;[reflexivity|];rewrite sum_value by lia;split;[lia|].
destruct(N.eq_dec(w2n(Ygw w(node+n2w 40)%w))0)as[Zl|Nz].
+right;assert(Zw:Ygw w(node+n2w 40)%w=n2w 0)by(rewrite<-Zl;symmetry;apply n2w_w2n).
split;[rewrite Zw;apply WORD_ADD_0|split;[rewrite Zl in*;cbn[YlCe]in*;unfold YO6;lia|unfold three_cells;repeat split;assumption]].
+left;lia.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n)by(intro Q;match goal with H:pos<>n|- _=>apply H end;rewrite<-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(Ykd n);rewrite YRn by lia;split;[lia|left;lia].
Qed.
Lemma YlCl(s t:state 64 F)w pos node nibs n r k:mapped s ->YOa s w ->env_is s(walking pos node nibs n) ->w2n pos<=w2n n ->evaluate(YAz,s)=(r,t) ->r<>Some TimeOut ->source_work YE YAz s=Some k ->k<=walk_round(w2n n) /\(r=None ->ordinaryDomain node/\exists pos' node',env_is t(walking pos' node' nibs n) /\w2n pos'<=w2n n/\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos/\k<=YO6/\three_cells w node node')).
Proof.
intros M W0 E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok YAz s _ _ 0 _ _ _ _ M E W0(YlCk pos node nibs n w Le)r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try contradiction;try(split;[exact Out|discriminate]); [destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &El&_&Q&D&p' &n' & -> &B)];try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QdYN.
Module QdYO.
Import Base.
Import panLang.
Import panSem.
Import Qa07 QeI Qaz.
Import List.
Import ListNotations.
Open Scope N_scope.
  Section Walk.
Context {F X:Type} (charge:prog 64->N) (p:prog 64) (frame:X->state 64 F) (good marked:X->Prop) (terminal edge:N) (progress:X->N).
Local Definition YlCm x fuel:=set_clock fuel(frame x).
Variable advance:forall x fuel r t k,good x ->evaluate(p,YlCm x fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(YlCm x fuel)=Some k ->k+progress x<=terminal \/exists y fuel' h,good y/\ fuel'<fuel/\ evaluate(p,YlCm y fuel')=(r,t) /\ source_work charge p(YlCm y fuel')=Some h/\ (k+progress x<=h+progress y \/marked x/\ k+progress x<=edge+h+progress y).
Theorem marked_walk fuel x r t k:good x ->evaluate(p,YlCm x fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(YlCm x fuel)=Some k ->exists path:list X,List.NoDup path/\ (forall y,List.In y path ->marked y) /\ k+progress x<=terminal+edge*N.of_nat(List.length path).
Proof.
intros small run ok work.
assert(trace:forall f x h,good x ->evaluate(p,YlCm x f)=(r,t) ->source_work charge p(YlCm x f)=Some h ->exists path:list X,List.NoDup path/\ (forall y,List.In y path ->marked y/\ exists n,n<=f/\ evaluate(p,YlCm y n)=(r,t)) /\ h+progress x<=terminal+edge*N.of_nat(List.length path)).
{ clear x k small run work;induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E ok W)as[stop|(y&f' &j&ys&lt&next&grade&spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path&unique&seen&cost).
destruct spent as[free|[mark paid]].
+exists path;split;[exact unique|split;[|lia]].
intros a prev;destruct(seen a prev)as[m(n&nf&visit)];split;[exact m|exists n;split;[lia|exact visit]].
+exists(x::path);split.
*constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n&nf&again)].
apply ok. eapply(Ya4S p(YlCm x f)n r t);[cbn;lia|exact E|exact again].
*split.
-- intros a[<-|prev];[split;[exact mark|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[m(n&nf&visit)];split;[exact m|exists n;split;[lia|exact visit]].
-- cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel x k small run work)as(path&unique&seen&cost).
exists path;split;[exact unique|split;[intros y Y;exact(proj1(seen y Y))|exact cost]].
Qed.
End Walk.
  Lemma YlCn {A0 B0:Type} (f1 f2 f3:A0->B0) (path:list A0) (all:list B0):List.NoDup path -> (forall x y,List.In x path ->List.In y path ->f1 x=f1 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f2 x=f2 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f3 x=f3 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f1 x<>f2 y/\ f1 x<>f3 y/\ f2 x<>f3 y) -> (forall x,List.In x path ->List.In(f1 x)all/\ List.In(f2 x)all/\ List.In(f3 x)all) ->3*N.of_nat(List.length path)<=N.of_nat(List.length all).
Proof.
intros U I1 I2 I3 D A.
assert(One:forall f:A0->B0,(forall x y,List.In x path ->List.In y path ->f x=f y ->x=y) ->List.NoDup(List.map f path)).
{ intros f I;clear -U I;induction path as[|x r IH];[constructor|cbn[List.map];inversion U as[|? ? N R];subst;constructor].
- intro Q;apply List.in_map_iff in Q as(y&E&Y);apply N;rewrite<-(I y x(or_intror Y) (or_introl eq_refl)E);exact Y.
- apply IH;[exact R|intros a b Ia Ib;apply I;right;assumption]. }
assert(Two:List.NoDup(List.app(List.map f1 path) (List.app(List.map f2 path) (List.map f3 path)))).
{ apply List.NoDup_app;[exact(One f1 I1)|apply List.NoDup_app;[exact(One f2 I2)|exact(One f3 I3)|]|].
- intros y Y Z;apply List.in_map_iff in Y as(a& <- &Ia);apply List.in_map_iff in Z as(b&E&Ib);exact(proj2(proj2(D a b Ia Ib)) (eq_sym E)).
- intros y Y Z;apply List.in_map_iff in Y as(a& <- &Ia);apply List.in_app_iff in Z as[Z|Z];apply List.in_map_iff in Z as(b&E&Ib).
+exact(proj1(D a b Ia Ib) (eq_sym E)).
+exact(proj1(proj2(D a b Ia Ib)) (eq_sym E)). }
assert(Inc:List.incl(List.app(List.map f1 path) (List.app(List.map f2 path) (List.map f3 path)))all).
{ intros y Y;rewrite !List.in_app_iff in Y;destruct Y as[Y|[Y|Y]];apply List.in_map_iff in Y as(a& <- &Ia);apply(A a Ia). }
pose proof(List.NoDup_incl_length Two Inc)as Le;rewrite !List.length_app,!List.length_map in Le;lia.
Qed.
End QdYO.
Module Q78.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QfA QdX QhP Qmv Qs1 QdIj.
Import IRBackCapDecoderItems QO8 Qxa Qab Qmg QKD QdIm.
Import QdYN QdYO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTl.
Section Walk.
Variable F:Type.
  Definition placed(s:state 64 F)pos node:=YNm YSn YPe(ValWord pos) (ValWord node)s.
Lemma placed_env s pos node nibs n:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is(placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,YNm in*;cbn[set_var set_locals locals]in U;rewrite !FLOOKUP_UPDATE in U.
cbn[assoc]in A;change YSn with(strlit "node")in U;change YPe with(strlit "pos")in U.
destruct(Ydr x(strlit "pos"))as[->|P];[destruct(decide _)as[Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(Ydr x(strlit "node"))as[->|N0];[destruct(decide _);congruence|].
destruct(decide _)as[Q|_];[congruence|];destruct(decide _)as[Q|_];[congruence|].
exact(E x v u A U).
Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. congruence. Qed.
Section Loop.
Variable s:state 64 F.
Variables(nibs:panSem.v 64) (n:word 64).
Definition W0:world:={|wm:=memory s;wg:=FLOOKUP(globals s)|}.
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YXN YAz).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YE loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YE loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YO6+4+h/\three_cells W0 node node').
Proof.
intros Le Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YE loop)with 4 in*.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YE loop)with 4 in W.
destruct(eval st YXN)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W;destruct(evaluate(YAz,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaB YE YAz(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(placed_env s pos node nibs n E).
destruct(YlCl F _ _ W0 pos node nibs n res j M' (YEl F s)E' Le B nt J)as[Cap Next].
rewrite<-YaR,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIS YaIF YAz eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Ykp]in W;destruct(YaB YE loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIM YPe YAz eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YPe(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yan YXN u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaR in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YSn)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIQ;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YSn(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold placed;rewrite<-YaIO;apply YaIP;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIJ x(dec_clock st)u N0 P0 B).
unfold st,placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition walk_cell i:=YaYG(i/(L+1)).
Definition walk_place i:word 64:=n2w(i mod(L+1)).
Lemma place_small i:w2n(walk_place i)=i mod(L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(Ykd n)as B;unfold wrap in B;pose proof(N.mod_lt i(L+1)ltac:(lia));change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma placed_index(p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<YCz*(L+1) /\walk_cell i=a/\walk_place i=p.
Proof.
intros D Le;destruct(YaYH a D)as(c&Small& ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c)by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p)mod(L+1)=w2n p)by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize YCz L Small Le;intros m l S B;nia.
Qed.
  Definition YlCo:list(word 64*word 64):=List.map(fun i=>(walk_cell i,walk_place i)) (List.map N.of_nat(List.seq 0(N.to_nat(YCz*(L+1))))).
Lemma YlCp:N.of_nat(List.length YlCo)=YCz*(L+1).
Proof. unfold YlCo;rewrite !List.length_map,List.length_seq;apply N2Nat.id. Qed.
Lemma pair_in a p:ordinaryDomain a ->w2n p<=L ->List.In(a,p)YlCo.
Proof.
intros D Le;destruct(placed_index p a D Le)as(i&Small& <- & <-);unfold YlCo;apply List.in_map_iff;exists i;split;[reflexivity|].
apply List.in_map_iff;exists(N.to_nat i);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Definition stays(x:word 64*word 64):Prop:=w2n(snd x)<=L/\exists node',three_cells W0(fst x)node' /\ordinaryDomain node'.
Lemma YlCq a:ordinaryDomain a ->2<w2n a.
Proof. intro D;pose proof(YCD a D)as[A _];refine(N.lt_le_trans _ _ _ _ A);vm_compute;reflexivity. Qed.
Lemma YlCr(a b c:word 64):(a+c)%w=(b+c)%w ->a=b.
Proof. intro Eq0;pose proof(f_equal(fun x=>(x-c)%w)Eq0)as Q;cbv beta in Q;rewrite !WORD_ADD_SUB in Q;exact Q. Qed.
Lemma YlCs path:List.NoDup path ->(forall x,List.In x path ->stays x) ->3*N.of_nat(List.length path)<=YCz*(L+1).
Proof.
intros U St;rewrite<-YlCp.
apply(YlCn(fun x=>x) (fun x=>((fst x+n2w 40)%w,snd x)) (fun x=>((fst x+n2w 48)%w,snd x)));[exact U|..].
- intros x y _ _ Eq0;exact Eq0.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply YlCr in Ea;congruence.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply YlCr in Ea;congruence.
- intros x y X Y;destruct(St x X)as[_(x' & (_&_&_&X1&X2&X3) &Dx)],(St y Y)as[_(y' & (_&_&_&Y1&Y2&Y3) &Dy)].
pose proof(YlCq _ Dx)as Gx;pose proof(YlCq _ Dy)as Gy.
repeat split;intro Eq0;assert(Ea:=f_equal fst Eq0);cbn[fst]in Ea.
+rewrite Ea,Y2 in X1;apply(f_equal(@w2n 64))in X1;discriminate X1.
+rewrite Ea,Y3 in X1;subst y';change(w2n(n2w 2:word 64))with 2 in Gy;lia.
+rewrite Ea,Y3 in X2;subst y';change(w2n(n2w 0:word 64))with 0 in Gy;lia.
- intros[a p]X;destruct(St _ X)as[Lp(x' & (D1&D2&D3&_) &_)];cbn[fst snd]in*;repeat split;apply pair_in;assumption.
Qed.
Definition loop_total:N:=2*(8+P)+1000*L+(YO6+4)*(YCz*(L+1)/3).
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YE loop(set_clock f(placed s pos node))=Some k ->k<=loop_total.
Proof.
intros Le Run Nt W.
destruct(marked_walk YE loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L)stays(2*(8+P)+1000*L) (YO6+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact Le|exact Run|exact Nt|exact W|].
- clear -M E;intros[nd ps]g o v h Fits Run Nt W;unfold QdYO.YlCm in*;cbn[fst snd]in*.
destruct(loop_step ps nd g o v h Fits Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lt&Run' &W' &Pay)];[left;lia|].
destruct Pay as[Pay|(-> &Pay&T)].
+right;exists(node',pos'),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|left;lia]]]].
+destruct(classic(ordinaryDomain node'))as[D'|Out].
*right;exists(node',ps),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|right;split;[split;[exact Fits|exists node';split;assumption]|lia]]]]].
*left;destruct(loop_step ps node' g' o v h' Le' Run' Nt W')as[B|(D2&_)];[unfold walk_round,YO6 in*;lia|].
exfalso;apply Out;exact D2.
- pose proof(YlCs path Un St)as Third;cbn[snd]in Cost;unfold loop_total.
assert(N.of_nat(List.length path)<=YCz*(L+1)/3)by(apply N.div_le_lower_bound;lia).
assert((YO6+4)*N.of_nat(List.length path)<=(YO6+4)*(YCz*(L+1)/3))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
  Definition walk_total(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YO6+4)*(YCz*(L+1)/3)).
Theorem trie_walk_work(s:state 64 F)nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->Ya s(strlit "nlen")n ->w2n n<=L ->Qb4.Ybr s(Yh guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YPe One(panLang.Const(n2w 0)) (Seq(While YXN YAz) (panLang.Return YaIV)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YO6+4)*(YCz*(w2n n+1)/3)).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YO6+4)*(YCz*(L+1)/3)).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.div_le_mono;[discriminate|apply N.mul_le_mono_l,N.add_le_mono_r;exact Le]. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YO6+4)*(YCz*(L+1)/3));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIV))).
eapply Ypt;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIW;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YPe(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Ydr x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];congruence|].
destruct(Ydr x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP(locals st)YSn)as[[[node]|fs|nm fs]|]eqn:NN.
2-4:assert(off:Yan YXN st=false)by(apply YaIQ;unfold Ya;intros w Hw;rewrite NN in Hw;discriminate Hw);rewrite YaR in J;cbn[work_layer]in J;rewrite off in J;change(Some(4+0)=Some j)in J;apply some_eq in J;subst j;unfold total;clear;generalize(walk_round(w2n n)) (1000*w2n n) ((YO6+4)*(YCz*(w2n n+1)/3));intros a b c;lia.
assert(Init:st=set_clock(clock st) (placed st(n2w 0)node)).
{ unfold placed;rewrite<-YaIO;apply YaIP;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env(n2w 0)node(clock st)res mid j ltac:(apply N.le_0_l)run nt J).
Qed.
  Definition walk_spec:spec:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>walk_total(w2n n)|_=>0 end) (fun _ _=>True).
Lemma walk_decl:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F(strlit "trie_walk")walk_spec.
Proof.
apply YhsU.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as<- <- <-.
destruct vs as[|a[|b[|c[|? ?]]]];try discriminate Sh;cbn[List.map snd]in Sh.
destruct c as[[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s(entry_env[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n(w2n n)M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold Ya;rewrite Ls;apply list_env;reflexivity.
Qed.
  Definition YlCt:N:=7000.
Definition YlCu:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=YlCt ->kx k) /\forall v w' k,k<=YlCt ->kr v w' k|_=>False end.
Definition splitting(b0:N) (a n c:word 64) (l:env) (_:world) (k:N):Prop:=exists i,l=[(strlit "i",ValWord i);(strlit "key",ValWord a);(strlit "n",ValWord n);(strlit "out",ValWord c)] /\w2n i<=w2n n/\k<=b0+200*w2n i.
Lemma nib_ok:@spec_ok F(strlit "key_to_nibbles")YlCu.
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
apply(body_ok F[]60 _ _ _ _ _(specs_nil)D eq_refl);intros vs w kx kr Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try discriminate Sh;try contradiction;destruct a as[[a]|?|? ?];try discriminate Sh;destruct c as[[c]|?|? ?];try discriminate Sh;destruct H as(Le&Hx&Hr).
unfold guestFn_key_to_nibbles;open_step;walk;try solve[apply Hx;unfold after,YlCt;lia].
apply(YeY(splitting 60 a n c)).
{ exists(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;unfold after;split;[apply N.le_0_l|lia]. }
intros l u k(i& -> &Li&Lk);reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlCt;lia].
all:try(apply(YeY(splitting 80 a n c));[eexists;split;[reflexivity|split;[exact Li|unfold after;lia]]|]).
all:try match goal with|- goes _ _ _ _ _ _ _ _ _ _=>intros l' u' k' (i' & -> &Li' &Lk');reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlCt;lia|apply Hr;unfold YlCt;lia]end.
all:try(intros l' u' k' (i' & -> &Li' &Lk');reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlCt;lia|apply Hr;unfold YlCt;lia]).
all:pose proof(Ykd n).
- assert(S4:w2n(i+n2w 4)%w=w2n i+4)by(apply YRn;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S4 in*;split;lia].
- assert(S1:w2n(i'+n2w 1)%w=w2n i'+1)by(apply YRn;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S1;split;lia].
Qed.
Definition lookup_table:specs:=[(strlit "key_to_nibbles",YlCu);(strlit "trie_walk",walk_spec)].
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=Eval vm_compute in walk64+7100.
Theorem trie_lookup_work:@Yb7 F YE(Yh guestFn_trie_lookup)trie_lookup_price.
Proof.
refine(Ypu F lookup_table 30 _[strlit "root";strlit "key_hash32"]_ _ _).
{ apply specs_cons;[exact nib_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,YlCu,walk_spec;open_step;walk.
all:unfold after in*.
all:try match goal with H:_<=walk_total(w2n(n2w 64)) |- _=>rewrite(Y1W 64 ltac:(reflexivity))in H;change(walk_total 64)with walk64 in H end.
all:unfold trie_lookup_price,walk64,YlCt in*;first[lia|vm_compute;discriminate].
Qed.
End Walk.
Eval vm_compute in(walk_total 64,trie_lookup_price).
End Q78.
Module QdYP.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QfA QdX QhP Qmv Qs1 QdIj.
Import IRBackCapDecoderItems QO8 Qxa Qab Qmg QdIm.
Import QdYN QdYO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTl.
Import Qad QaP Q78 Qzz QqW QbTJ QAn.
  Definition YlCv:N:=(2952790016-2701131776)/56.
Definition YlCw(m:Yxn)kinds live:Prop:=holds(Ylb kinds live)m/\ (forall n,live n ->w2n n+YcY(kinds n)<=w2n Yy) /\ (forall a b,live a ->live b ->a<>b ->w2n a+YcY(kinds a)<=w2n b \/w2n b+YcY(kinds b)<=w2n a).
Lemma YlCx:ordinaryDomain(n2w 0) ->False.
Proof. intro D;pose proof(proj1(YCD _ D))as A;vm_compute in A;apply A;reflexivity. Qed.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(Q78.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(Q78.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(Ylb kinds live)(memory s).
Hypothesis Key:YyO s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+YcY(kinds x)<=w2n Yy.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+YcY(kinds a)<=w2n b \/w2n b+YcY(kinds b)<=w2n a.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YXN YAz).
Lemma graph_step pos node f r t k:w2n pos<=L ->YfI live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YE loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\YfI live node' /\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YE loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YO6+4+h/\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YE loop)with 4 in*.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YE loop)with 4 in W.
destruct(eval st YXN)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YAz,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaB YE YAz(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(Q78.placed_env F s pos node nibs n E).
destruct(YlCl F _ _ W0 pos node nibs n res j M' (YEl F s)E' Le B nt J)as[Cap Next].
rewrite<-YaR,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIS YaIF YAz eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Ykp]in W;destruct(YaB YE loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIM YPe YAz eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,Q78.placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YPe(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yan YXN u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaR in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YSn)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIQ;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YSn(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold Q78.placed;rewrite<-YaIO;apply YaIP;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIJ x(dec_clock st)u N0 P0 B).
unfold st,Q78.placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:YfI live node').
{ assert(Cu:YgFN(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,Q78.placed,YNm;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split; [exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgFZ(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x&y&Nx&Lx&_).
unfold Ya in Nx;change(strlit "node")with YSn in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition still(x:word 64*word 64):Prop:=w2n(snd x)<=L/\ordinaryDomain(fst x) /\live(fst x) /\kinds(fst x)=extension_block.
Definition YlCy(x:word 64*word 64):N:=(w2n(fst x)-2701131776)/56*(L+1)+w2n(snd x).
Lemma YlCz x:still x ->YlCy x<YlCv*(L+1).
Proof.
destruct x as[a p];intros(Lp&D&Lv&K);unfold YlCy;cbn[fst snd]in*.
pose proof(proj1(YCD _ D))as Low;pose proof(Below a Lv)as High;rewrite K in High;cbn[YcY]in High.
change(2701131776<=w2n a)in Low;change(w2n a+56<=2952790016)in High.
assert(Q:(w2n a-2701131776)/56+1<=YlCv).
{ unfold YlCv;replace((w2n a-2701131776)/56+1)with((w2n a-2701131776+1*56)/56)by(rewrite N.div_add by discriminate;reflexivity);apply N.div_le_mono;[discriminate|lia]. }
clear -Lp Q;revert Lp Q;generalize((w2n a-2701131776)/56)YlCv L(w2n p);intros u v l q;nia.
Qed.
Lemma YlD0 x y:x+56<=y ->x/56<y/56.
Proof. intro H;apply N.lt_le_trans with((x+1*56)/56);[rewrite N.div_add by discriminate;lia|apply N.div_le_mono;[discriminate|lia]]. Qed.
Lemma YlD1 x y:still x ->still y ->YlCy x=YlCy y ->x=y.
Proof.
destruct x as[a p],y as[b q];intros(Lp&D&Lv&K) (Lq&D' &Lv' &K')Eq;unfold YlCy in Eq;cbn[fst snd]in*.
pose proof(proj1(YCD _ D))as Low;pose proof(proj1(YCD _ D'))as Low';change(2701131776<=w2n a)in Low;change(2701131776<=w2n b)in Low'.
assert(Both:(w2n a-2701131776)/56=(w2n b-2701131776)/56/\w2n p=w2n q).
{ clear -Lp Lq Eq;revert Lp Lq Eq;generalize((w2n a-2701131776)/56) ((w2n b-2701131776)/56)L(w2n p) (w2n q);intros u v l x y;intros;assert(u=v)by nia;subst;lia. }
destruct Both as[Qa Qp];assert(p=q)as ->by(rewrite<-(n2w_w2n p),<-(n2w_w2n q),Qp;reflexivity).
destruct(classic(a=b))as[->|N0];[reflexivity|exfalso].
destruct(Apart a b Lv Lv' N0)as[H|H];rewrite ?K,?K' in H;cbn[YcY]in H.
- pose proof(YlD0(w2n a-2701131776) (w2n b-2701131776)ltac:(lia));lia.
- pose proof(YlD0(w2n b-2701131776) (w2n a-2701131776)ltac:(lia));lia.
Qed.
Lemma YlD2 path:List.NoDup path ->(forall x,List.In x path ->still x) ->N.of_nat(List.length path)<=YlCv*(L+1).
Proof.
intros U St;set(all:=List.map N.of_nat(List.seq 0(N.to_nat(YlCv*(L+1))))).
assert(Len:List.length all=N.to_nat(YlCv*(L+1)))by(unfold all;rewrite List.length_map,List.length_seq;reflexivity).
assert(Nd:List.NoDup(List.map YlCy path)).
{ clear Len all;induction U as[|x l Out U IH];[constructor|cbn[List.map];constructor].
- intro I;apply List.in_map_iff in I as(y&Eq&Iy);apply Out;rewrite<-(YlD1 y x(St y(or_intror Iy)) (St x(or_introl eq_refl))Eq);exact Iy.
- apply IH;intros y I;apply St;right;exact I. }
pose proof(List.NoDup_incl_length Nd(l':=all))as Le;rewrite List.length_map,Len in Le.
assert(Inc:List.incl(List.map YlCy path)all).
{ intros c I;apply List.in_map_iff in I as(x& <- &Ix);pose proof(YlCz x(St x Ix))as B.
apply List.in_map_iff;exists(N.to_nat(YlCy x));split;[apply N2Nat.id|apply List.in_seq;lia]. }
specialize(Le Inc);lia.
Qed.
Definition graph_total:N:=2*(8+P)+1000*L+(YO6+4)*(YlCv*(L+1)).
Theorem graph_loop_work pos node f r t k:w2n pos<=L ->YfI live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YE loop(set_clock f(placed s pos node))=Some k ->k<=graph_total.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YE loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L/\YfI live(fst x))still(2*(8+P)+1000*L) (YO6+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold QdYO.YlCm in*;cbn[fst snd]in*.
destruct(graph_step ps nd g o v h Fits Lv Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lv' &Lt&Run' &W' &Pay)];[left;lia|].
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[|lia]].
split;[exact Fits|cbn[fst];split;[exact D0|]].
destruct T as(_&_&_&Tag&_);destruct Lv as[->|Lv];[exfalso;exact(YlCx D0)|split;[exact Lv|]].
destruct(Graph nd Lv)as(Tg&_);unfold Ygw,Q78.W0 in Tag;cbn[wm]in Tag.
assert(Same:YmN(kinds nd)=n2w 2)by(rewrite<-Tg;exact Tag);destruct(kinds nd);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)].
- pose proof(YlD2 path Un St)as Third;cbn[snd]in Cost;unfold graph_total.
assert((YO6+4)*N.of_nat(List.length path)<=(YO6+4)*(YlCv*(L+1)))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
Definition graph_price(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YO6+4)*(YlCv*(L+1))).
Theorem graph_walk_work(s:state 64 F)nb n L kinds live root:YlCw(memory s)kinds live ->YfI live root ->Ya s(strlit "node")root ->YyO s nb(w2n n) ->mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->Qb4.Ybr s(Yh guestFn_trie_walk) (graph_price L).
Proof.
intros(Graph&Below&Apart)Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YPe One(panLang.Const(n2w 0)) (Seq(While YXN YAz) (panLang.Return YaIV)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YO6+4)*(YlCv*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YO6+4)*(YlCv*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold graph_price;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YO6+4)*(YlCv*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIV))).
eapply Ypt;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIW;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YPe(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Ydr x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(Ydr x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YSn=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold Q78.placed;rewrite<-YaIO;apply YaIP;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(graph_loop_work st nb n kinds live M Env Fx Graph Key Below Apart(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition graph_64:N:=Eval vm_compute in graph_price 64.
Print graph_64.
End QdYP.
Module QdYQ.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT QdX Qfb Qik Qga Qoe QhP Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe7 Qaz QbZ Qap QT QN QdX QhP Qbt QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlD3:N:=Eval vm_compute in Q78.trie_lookup_price.
Definition YlD4:specs:=[(strlit "heap_mark",Yfg 100);(strlit "alloc",Yfg 100);(strlit "heap_release",Yfg 100); (strlit "keccak256",priced sharp_price YkQv);(strlit "trie_lookup",Yfg YlD3)].
Lemma YlD5 F:@specs_ok F YlD4.
Proof.
unfold YlD4;apply specs_cons;[apply Yhx0|apply specs_cons;[apply YQi|apply specs_cons;[apply Yhx1|]]].
apply specs_cons;[apply keccak_spec|].
apply specs_cons;[eapply(YuX F _ _ _ _ _);[look_up|exact(Q78.trie_lookup_work F)]|].
apply specs_nil.
Qed.
Definition hash_steps:N:=Eval vm_compute in sharp_steps 20.
Lemma YlD6:sharp_steps(w2n(n2w 20:word 64))=hash_steps.
Proof. vm_compute;reflexivity. Qed.
Definition leaf_steps:N:=Eval vm_compute in YlD3+hash_steps+2000.
Local Opaque sharp_steps.
Theorem Y5W F:@Yb7 F YE(Yh guestFn_ws_account_leaf)leaf_steps.
Proof.
refine(Ypu F YlD4 30 _[strlit "addr"]_(YlD5 F)_).
intros vs w L;destruct vs as[|a[|? ?]];try discriminate L;clear L.
unfold guestFn_ws_account_leaf,YlD4;open_step;walk.
all:unfold after in*;cbn[sharp_price]in*.
all:try match goal with H:_<=sharp_steps _|- _=>rewrite YlD6 in H end.
all:unfold leaf_steps,hash_steps,YlD3 in*;lia.
Qed.
Print leaf_steps.
Print Assumptions Y5W.
End QdYQ.
Module QOB.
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
Import Qb4 QaR Qe7 Qaz QbZ Qap QT QN QQ QdX QhP Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import Qad QaP Q78 Qzz QqW QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qcr QcY Qbb.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Rules.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma flat_seq s p q a b:work s p a ->(forall u,evaluate(p,s)=(None,u) ->work u q b) ->work s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J).
pose proof(Q u eq_refl _ _ _ E Nt Hw).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma flat_bind s key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma flat_call s kind f args a:kind=None \/kind=Some(None,None) -> (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->work s(panLang.Call kind f args) (YE(panLang.Call kind f args)+a).
Proof.
intros Kd P r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ B Good J)as X.
destruct Kd as[->| ->];destruct o as[res|];try destruct res;cbn beta iota in W;injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+a)end;lia.
Qed.
  Lemma YlD7 f(Sp:spec)s args body ls rt n:@QdX.spec_ok F f Sp ->mapped s ->QJ.entry_call s f args body ls rt -> (forall vs w,extra.OPT_MMAP(eval s)args=Some vs ->Sp vs w(fun k=>k<=n) (fun _ _ k=>k<=n)) ->work(set_locals ls(dec_clock s))body n.
Proof.
intros Ok M(vs&Args&L&_)Pre r t k E Nt W.
rewrite(proj1 M)in L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool eqn:Q in L;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Q as[_ Q];apply bool_decide_spec in Q.
assert(Sh:List.map snd ps=List.map(shape_of(a:=64))vs)by(clear -Q;induction Q as[|p v ps vs H Q IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]]).
pose proof(Ok _ _ _ D _ _ vs _ _(M:mapped(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s))) (YEl F _)eq_refl Sh(Pre vs _ Args)r t k E Nt W)as H.
destruct r as[[]|];try exact H;destruct H as(w' &_&H);exact H.
Qed.
Lemma YlD8 f s args body ls rt n:@QdX.spec_ok F f(Yfg n) ->mapped s ->QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body n.
Proof. intros Ok M En;apply(YlD7 f _ s args body ls rt n Ok M En);intros vs w _;split;[intros k H;exact H|intros _ _ k H _;exact H]. Qed.
End Rules.
Import Qan Qaa.
Open Scope N_scope.
  Definition slab_forest {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaG=Some(ValWord nib) /\ Yb6 s Yc1 Yc0 YG/\ memory s(ws+n2w 24)%w=Word child/\holds(Ylb kinds live)(memory s) /\ (YfI live child/\(forall n,live n ->w2n ws+40<=w2n n/\w2n n+YcY(kinds n)<=w2n top) /\ (forall a b,live a ->live b ->a<>b ->w2n a+YcY(kinds a)<=w2n b \/w2n b+YcY(kinds b)<=w2n a) /\ w2n ws+40<=w2n top/\w2n top<=w2n Yy/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws).
Definition YlW:list mlstring:=[strlit "ws";YaG;strlit "keccak_st";strlit "keccak_pad"].
Lemma YlD9 kinds live top a(n:word 64):live n ->w2n n+YcY(kinds n)<=w2n(top:word 64) -> (a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=Qxs.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n top.
Proof.
intros Lv Fit At;pose proof(w2n_lt top)as T;destruct At as[->|Field].
- destruct(kinds n);cbn[YcY]in Fit;lia.
- destruct(kinds n);cbn[YcY]in Fit;try contradiction.
+subst a;rewrite Yo by lia;lia.
+destruct Field as(i&Small& ->);unfold Qxs.slot_address;rewrite Yo by lia;lia.
Qed.
Lemma slab_move {F}(s t:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live -> (forall key,List.In key YlW ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->slab_forest t ws top child nib kinds live.
Proof.
intros(W&N& (K1&K2&K) &C&G&R)Gl Me.
pose proof R as(_&Fit&_&Room&_);pose proof(w2n_lt top)as T.
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yo by lia;lia|rewrite Yo by lia;lia]|split;[|exact R]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(Lo&Hi);destruct(YlD9 kinds live top a n Lv Hi At)as(X&Y);apply Me;lia.
Qed.
Lemma slab_graph {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlCw(memory s)kinds live.
Proof.
intros(_&_&_&_&G&_&Fit&Apart&_&Lim&_);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
End QOB.
Module QdYR.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QdX Qfb Qik Qga Qoe Qlx QhP Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QhP QaY QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QKD QdIm.
Import Qaj Qam Qad QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qae QcY QaKM Qbb QXo.
Import Qad QbIV QCS QXo QaY Qbb QaKM QAn Q78 QdYP QdYQ QOB Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Local Abbreviation kept:=(@QaY.discard).
Lemma work_most(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma flat_return(s:state 64 F)e:work s(panLang.Return e) (YE(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite YaR in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl. Qed.
Lemma look_known:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookb,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma nibs_known:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma steps_known:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  Lemma entered(s:state 64 F)f args body ls rt ps b sh vs:panSem.code s=Yi ->FLOOKUP Yi f=Some(ps,(b,sh)) ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->body=b/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof.
intros C D Ev(vs0&Args&L&_);rewrite Ev in Args;injection Args as<-;rewrite C in L;unfold lookup_code in L;rewrite D in L.
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma loaded_field(u:state 64 F)ws v:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) ->eval u(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]))=Some v ->v=panSem.Val(memory u(ws+n2w 24)%w).
Proof.
intros W E.
assert(A:eval u(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)])=Some(ValWord(ws+n2w 24)%w)).
{ exact(YdJ u(strlit "ws")ws 24 W). }
cbn[eval]in E;cbn[eval]in A;rewrite A in E;cbn in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition look_price:N:=Eval vm_compute in YlCt+graph_64+100.
Theorem look_forest_work(e:state 64 F)ws top child nib kinds live key:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb look_price.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lim&Fr&Nw).
pose proof(w2n_lt ws)as Tw.
refine(work_most e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(YlD7(strlit "key_to_nibbles")_ e _ body ls rt YlCt(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaG)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as<-;cbn[YlCu].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaG);rewrite N0;reflexivity. }
destruct(Qi7.call_none _ _ _ _ Eu)as(b&ls&rt&v&z&En&Run&Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)nibs_known Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YaGO e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz&Mz).
pose proof(YcDx e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:YyO u nib 64).
{ rewrite Back;exact Pz. }
pose proof(slab_move e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaG);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)steps_known Args2 En2)as(-> & ->).
match goal with|- Qb4.Ybr ?x _ _=>set(e2:=x)end.
exact(graph_walk_work F e2 nib(n2w 64)64 kinds live child(slab_graph u ws top child nib kinds live Fu)Lc eq_refl Pu Mu eq_refl eq_refl ltac:(vm_compute;discriminate)).
- vm_compute;discriminate.
Qed.
Lemma alloc_known:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Definition leaf_price:N:=Eval vm_compute in look_price+hash_steps+1000.
Lemma globals_step(s z:state 64 F):Yx z=Yx s ->memory z=memory s/\globals z=globals s.
Proof. intro E;split;[exact(f_equal fst E)|exact(f_equal snd E)]. Qed.
Theorem leaf_forest_work(e:state 64 F)ws top child nib kinds live hp addr:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "addr")addr ->Yn e hp ->w2n top<=w2n hp ->w2n hp<=w2n Yy ->work e leafb leaf_price.
Proof.
intros M Fo Ad Hp Top Lim.
pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lt&Fr&Nw).
refine(work_most e _ _ _(flat_bind e _ _ _ _ _ _ _ _ _)_).
{ intros body ls rt En;exact(YlD8(strlit "heap_mark")e _ body ls rt 100(Yhx0 F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_&Mg);destruct(globals_step e z Mg)as(Mz&Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YI _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YlD8(strlit "alloc")s1 _ b1 l1 r1 100(YQi F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)alloc_known eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdX e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p&Hp1&Grow&Q1& -> &Mz1&Gz1).
assert(p=hp)as ->.
{ change(FLOOKUP(globals s1)(strlit "heap_ptr")=Some(ValWord p))in Hp1;rewrite G1 in Hp1;unfold Yn in Hp;rewrite Hp in Hp1;now injection Hp1. }
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
set(s2:=set_var _(ValWord hp) (set_locals(locals s1)z1)).
assert(M2:mapped s2)by exact(YI _ _ _ _ Run1 M1).
assert(E2:memory s2=memory e)by(transitivity(memory z1);[reflexivity|rewrite Mz1;exact E1]).
assert(G2:forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals s2)key=FLOOKUP(globals e)key).
{ intros key Ne;change(globals s2)with(globals z1);rewrite Gz1,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;apply Ne;congruence|].
change(FLOOKUP(globals s1)key=FLOOKUP(globals e)key);now rewrite G1. }
assert(F2:slab_forest s2 ws top child nib kinds live).
{ refine(slab_move e s2 ws top child nib kinds live Fo _(fun a _ _=>f_equal(fun m=>m a)E2)).
intros key I;apply G2;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(A2:FLOOKUP(locals s2)(strlit "addr")=Some(ValWord addr)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "addr")=Some(ValWord addr)).
rewrite !FLOOKUP_UPDATE;repeat destruct(decide _)as[Bad|_];try discriminate Bad;exact Ad. }
assert(H2:FLOOKUP(locals s2)(strlit "h")=Some(ValWord hp)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "h")=Some(ValWord hp)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction]. }
refine(flat_seq s2 _ _ _ _(flat_call s2 _ _ _ _(or_intror eq_refl)_)_).
{ intros b3 l3 r3 En3.
refine(YlD7(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as<-;unfold priced;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ YlD6)). }
intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M2).
pose proof(YfOZ s2 u _ _(proj1 M2)Eu)as Gu.
destruct(Qi7.call_none _ _ _ _ Eu)as(_&_&_&_&zu&_&_&Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2&_& (Ks&Kp&Als&Alp&Sp1&Sp2) &_).
assert(Fu:slab_forest u ws top child nib kinds live).
{ refine(slab_move s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(YbnI s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);pose proof(w2n_lt Yy);lia. }
pose proof Fu as(Wu&_&_&Cu&_).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4&Av&_);cbn[extra.OPT_MMAP]in Av|- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(loaded_field u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)look_known Args4 En4)as(-> & ->).
match goal with|- Qb4.Ybr ?x _ _=>set(e4:=x)end.
refine(look_forest_work e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YI _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YlD8(strlit "heap_release")s5 _ b5 l5 r5 100(Yhx1 F)M5 En5). }
intros u5 _;apply flat_return. }
vm_compute;discriminate.
Qed.
End Leaf.
Print look_price. Print leaf_price.
End QdYR.
Module QdYS.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg QbQ Qbf Qs1 QdIj QdXr.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCh:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfg room_cost).
Proof.
apply(YuX F _ _ _ _ _ alloc_lookup);pose proof YiCh as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWz 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfg room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yg9.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykw(w2n p)0(w2n len)) ->k<=count_steps Yg9.
Proof. pose proof(YkO5(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem item_price:@Yb7 F YE(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb7 F YE(Yh guestFn_rlp_list_count) (count_steps Yg9).
Proof.
refine(Ypu F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yg9 in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(YeY(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Yds F(YaN decode_table).
Proof.
apply set_price;[exact(YWz 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydp(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb7 F YE(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydp _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Yeg _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yg9,item_cost,decode_cost).
End QdYS.
Module QdYT.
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
Import QaR Qe7 Qaz QbZ QT QN QdX QhP Qmg Qs1 QdIj QdXr QdYS QOB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi source_work affine_prices.
  Definition item_slice(n:N):N:=1000+count_steps n.
Definition YlDA(n:N):N:=item_slice n+1000.
Lemma YlDB p n:p<wrap ->n<=wrap ->Ykw p 0 n<=n.
Proof. intros;span_facts;lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. intro H;unfold count_steps;apply N.add_le_mono_l,N.mul_le_mono_l;exact H. Qed.
Lemma YlDC(p len n:word 64)k:w2n n<=w2n len ->k<=count_steps(Ykw(w2n p)0(w2n n)) ->k<=count_steps(w2n len).
Proof.
intros Le K;refine(N.le_trans _ _ _ K(count_mono _ _(N.le_trans _ _ _(YlDB _ _(Ykd p) (N.lt_le_incl _ _(Ykd n)))Le))).
Qed.
Lemma YlDD(len n:word 64):len<>n2w 0 ->w2n n<=w2n(len-n2w 1)%w ->w2n n<=w2n len.
Proof.
intros Nz Le;assert(P:0<w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
rewrite(QEB.one_less len P)in Le;lia.
Qed.
Lemma YlDE(a b:word 64):(if asm.word_cmp Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;tests;numbers;lia. Qed.
Lemma YlDF(a b:word 64):(if asm.word_cmp Equal a b then n2w 1 else n2w 0:word 64)=n2w 0 ->a<>b.
Proof. intros H E;subst;tests;numbers;congruence. Qed.
Lemma YlDG(a b n:word 64):w2n b<=w2n a ->w2n n<=w2n(a-b)%w ->w2n n<=w2n a.
Proof. intros Le H;rewrite(Qs1.sub_value a b Le)in H;lia. Qed.
Ltac shorten:=match goal with E:(if asm.word_cmp Equal ?l(n2w 0)then _ else _)=n2w 0,K:?k<=count_steps(Ykw _ 0(w2n ?n)) |- _=>apply YlDF in E;assert(k<=count_steps(w2n l))by(refine(YlDC _ l n k _ K);apply(YlDD l n E);repeat match goal with G:(if asm.word_cmp Lower _ _ then _ else _)=n2w 0|- _=>apply YlDE in G end;first[assumption|eapply YlDG;eassumption])end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Section Slices.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_lookup:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  End Slices.
Definition YlDH:N:=Eval vm_compute in YlDA(2952790016-2701132496).
Print YlDH.
End QdYT.
Module QdYU.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 Qaz QbZ QT QN QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QqW QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QdYR QdYT Qau.
    Definition Ydpw(live:word 64->Prop)(v:word 64):Prop:=YfI live(v-n2w 1)%w.
    Section Read.
Context {F:Type}.
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Local Abbreviation work:=(@Qb4.Ybr F).
    End Read.
End QdYU.
Module QdYV.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 Qaz QbZ Qap QT QN QdX QBz Qje QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QdYR QdYT Qau QdYU QbL.
  Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Definition storage_tail:prog 64:=ltac:(let b:=eval cbv[Yh guestFn_ws_get_storage body]in(Yh guestFn_ws_get_storage)in match b with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ ?t)))=>exact t end).
Section Tail.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@Qb4.Ybr F).
Lemma flat_if s g p q a:(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work s p a) ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0 ->work s q a) ->work s(If g p q) (YE(If g p q)+a).
Proof.
intros P Q r t k E good W;rewrite YaR in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:G;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct v as[[w]|x|x y];try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-?YaR in W.
- apply bool_decide_spec in Z;destruct(YaB YE q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q w eq_refl Z _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
- assert(Nz:w<>n2w 0)by(intros ->;rewrite bool_decide_eq_true_2 in Z by reflexivity;discriminate Z).
destruct(YaB YE p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl Nz _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
Qed.
Lemma YlDI s:work s panLang.Skip 1.
Proof. intros r t k _ _ W;rewrite YaR in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. Qed.
  Lemma guard_off s u g q:(forall t,evaluate(q,s)<>(None,t)) ->evaluate(If g q panLang.Skip,s)=(None,u) ->u=s/\exists w,eval s g=Some(ValWord w) /\w=n2w 0.
Proof.
intros Out;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[v|];[|intros B;discriminate B].
destruct v as[[w]|x|x y];try(intros B;discriminate B);destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- rewrite evaluate_eqn;cbn[evaluate_body];intros B;injection B as<-;split;[reflexivity|exists w;split;[reflexivity|apply bool_decide_spec in Z;exact Z]].
- intro B;exfalso;exact(Out u B).
Qed.
Definition YlDJ:N:=Eval vm_compute in sharp_steps 32.
Definition tail_price:N:=Eval vm_compute in look_price+YlDJ+YlDH+10000.
End Tail.
Print tail_price.
End QdYV.
Module QdYW.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QdX Qfb Qik Qga Qoe Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 Qaz QbZ Qap QT QN QdX QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QdYR QdYT Qau QdYU QbL.
  Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Import QdYV.
  Definition walkb0:prog 64:=Yh guestFn_trie_walk.
Definition YlDK:prog 64:=match walkb0 with Dec _ _ _(Seq w _)=>w|_=>panLang.Skip end.
Definition YlDL:prog 64:=match YlDK with While _ b=>b|_=>panLang.Skip end.
Definition no_leaf:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Local Opaque evaluate Yi guestAst source_work YlDL.
Local Abbreviation lookz:=(Yh guestFn_trie_lookup).
Lemma YNG {F} (s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->@Qb4.Ybr F(set_var key v s)q n) -> @Qb4.Ybr F s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
rewrite<-?YaR in W;change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(bool_decide _)eqn:Bs;cbn beta iota in W;[|injection W as<-;lia].
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J);lia.
Qed.
Definition YlDM:N:=Eval vm_compute in YlCt+300.
Definition YlDN:N:=Eval vm_compute in YlDM+YlDJ+10000.
Print YlDN.
End QdYW.
Module QdYX.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbf QbQ QdX Qfb QxI Qik Qga Qoe Qlx Qn1 Qpi QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe7 QU Qaz QbZ QT QN QQ Qk3 QdX Qbf QBz QDJ Qs1 QEB QsA Qpi QrO QBT Qvr.
Import QbQ Qbf Qs1 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpi QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import QdYR QdYT Qau QdYU QbL QdYV QdYW Qk3 QlO.
  Local Abbreviation work:=(@Qb4.Ybr _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Lemma seq_none {F} (s u:state 64 F)p q:evaluate(Seq p q,s)=(None,u) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]m];[discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma if_none {F} (s u:state 64 F)g p q:evaluate(If g p q,s)=(None,u) ->exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma YlDO {F} (s u:state 64 F)x e:evaluate(Assign Local x e,s)=(None,u) ->exists v,eval s e=Some v/\u=set_var x v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-;exists v;split;reflexivity|discriminate E].
Qed.
Lemma skip_none {F} (s u:state 64 F):evaluate(panLang.Skip,s)=(None,u) ->u=s.
Proof. intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;congruence. Qed.
Lemma YlDP {F} (s:state 64 F)p n:mapped s ->(match Ydp Yta p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q r t k E Nt W;destruct(Ydp Yta p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
exact(N.le_trans _ _ _(Yeg _ Yvz _ _ P s _ _ _ M E Nt W)Q).
Qed.
Lemma keep {F} (s:state 64 F)x y v w:x<>y ->Ya s x w ->Ya(set_var y v s)x w.
Proof. intros N H;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[congruence|exact H]. Qed.
Lemma put {F} (s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Q];[reflexivity|congruence]. Qed.
Lemma YlDQ:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlDR:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_scan base rate n b:n<=b ->Qk3.scan_steps base rate n<=base+rate*(b/8+7).
Proof.
intro L;unfold Qk3.scan_steps;pose proof(N.Div0.div_le_mono n b 8 L);pose proof(N.mod_lt n 8 ltac:(discriminate)).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma copy_at {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va&vb&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlDQ A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwB _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Lemma zero_at {F} (s:state 64 F)a c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memzero") [a;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va,extra.OPT_MMAP(eval s) [a;c]=Some[va;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlDR A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwC _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 36 65 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
  Definition YlDS:exp 64:=Cmp Lower(Var Local(strlit "start")) (Var Local(strlit "buf_len")).
Definition YlDT:prog 64:=Assign Local(strlit "avail") (Op Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition YlDU:prog 64:=If(Cmp Lower(Var Local(strlit "size")) (Var Local(strlit "avail"))) (Assign Local(strlit "avail") (Var Local(strlit "size")))panLang.Skip.
Definition YlDV:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "out");Op Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition YlDW:prog 64:=panLang.Call(Some(None,None)) (strlit "memzero") [Op Add[Var Local(strlit "out");Var Local(strlit "avail")];Op Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Lemma read_shape:readb=Dec(strlit "avail")One(panLang.Const(n2w 0)) (Seq(If YlDS(Seq YlDT(Seq YlDU YlDV))panLang.Skip) (Seq YlDW(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlDX {F} (s u:state 64 F)sz a:Ya s(strlit "size")sz ->Ya s(strlit "avail")a ->evaluate(YlDU,s)=(None,u) ->Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz.
Proof.
intros Sz Av E;destruct(if_none _ _ _ _ _ E)as(w&G&E2).
assert(G2:w=if word_lo sz a then n2w 1 else n2w 0).
{ cbn[eval lookup_kvar]in G;unfold Ya in Sz,Av;rewrite Sz,Av in G;cbn[ValWord word_cmp]in G;destruct(word_lo sz a);injection G as<-;reflexivity. }
rewrite word_lo_w2n in G2;destruct(w2n sz<?w2n a)eqn:C;subst w.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E2;cbn iota in E2.
destruct(YlDO _ _ _ _ E2)as(v&V& ->);cbn[eval lookup_kvar]in V;unfold Ya in Sz;rewrite Sz in V;injection V as<-.
split;[apply keep;[discriminate|exact Sz]|exists sz;split;[apply put|apply N.le_refl]].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E2;cbn iota in E2;rewrite(skip_none _ _ E2).
split;[exact Sz|exists a;split;[exact Av|apply N.ltb_ge in C;exact C]].
Qed.
Lemma YlDY {F} (s u:state 64 F)f args x w:evaluate(panLang.Call(Some(None,None))f args,s)=(None,u) ->Ya s x w ->Ya u x w.
Proof. intros E H;destruct(Qi7.call_none _ _ _ _ E)as(_&_&_&_&y&_&_&Back);unfold Ya;rewrite Back;exact H. Qed.
Lemma YlDZ {F} (s u:state 64 F):evaluate(YlDT,s)=(None,u) ->exists a,u=set_var(strlit "avail") (ValWord a)s.
Proof.
intro E;destruct(YlDO _ _ _ _ E)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V.
cbn[lookup_kvar]in V;destruct(FLOOKUP(locals s)(strlit "buf_len"))as[[[a]| |]|],(FLOOKUP(locals s)(strlit "start"))as[[[b]| |]|];try discriminate V;cbn in V;injection V as<-;eexists;reflexivity.
Qed.
Definition short_read:N:=Eval vm_compute in 2000+(38+96*(32/8+7))+(36+65*(32/8+7)).
Theorem YlDa {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=32 ->work s readb short_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(work_most s _ _ _(YNG s _ _ _ _(1+((300+(38+96*(32/8+7)))+(1+((200+(36+65*(32/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(work_most s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(32/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(work_most s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(32/8+7))) (YlDP s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YI _ _ _ _ Em M1)as Mm;destruct(YlDZ _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(work_most m _ _ _(flat_seq m _ _ 50(30+(38+96*(32/8+7))) (YlDP m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu Mm)as Mu;destruct(YlDX _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(work_most u _ _ _(flat_call u _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 32 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(work_most _ _ _ _(YlDI _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YI _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlDZ _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlDX _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlDY _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlDY _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su&b&Ab&Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=32).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(work_most u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(32/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(zero_at u _ _ _ 32 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(work_most _ _ _ _(flat_return _ _)_);vm_compute;discriminate.
Qed.
Print short_read.
  Definition YlDb k:exp 64:=panLang.Load panLang.One(Op Add[Var Global(strlit "ev");panLang.Const(n2w k)]).
Definition YlDc:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "ns");YlDb 8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YlDd:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq(If _ g _)_))=>g|_=>panLang.Skip end.
Definition YlDe:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition push_full:prog 64:=match YlDd with Seq a _=>a|_=>panLang.Skip end.
Definition YlDf:prog 64:=match YlDd with Seq _(Dec _ _ _(Seq a _))=>a|_=>panLang.Skip end.
Definition YlDg:prog 64:=match YlDd with Seq _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YlDh:exp 64:=Cmp NotLower(Var Local(strlit "sp")) (Var Local(strlit "cap")).
Lemma push_shape:pushb=Dec(strlit "sp")One(YlDb 16) (Dec(strlit "cap")One(YlDb 232) (Seq(If YlDh YlDd panLang.Skip)YlDe)).
Proof. vm_compute;reflexivity. Qed.
Lemma grow_shape:YlDd=Seq push_full(Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq YlDf(DecCall(strlit "ns")One(strlit "scratch_alloc") [Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] (Seq YlDc YlDg)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlDi:exists g e,YlDf=If g(Assign Local(strlit "ncap")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma Yktj:exists g e,push_full=If g(Raise(strlit "EvmErr")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlDj {F} (s u:state 64 F)t e:evaluate(Raise t e,s)=(None,u) ->False.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E.
Qed.
Definition alloc_fee:N:=Eval vm_compute in match YaN(YkW2 YkYV) (strlit "scratch_alloc")with Some n=>n|None=>0 end.
Print alloc_fee.
Lemma YlDk {F} (s:state 64 F)args body ls rt:mapped s ->QJ.entry_call s(strlit "scratch_alloc")args body ls rt ->work(set_locals ls(dec_clock s))body alloc_fee.
Proof.
intros M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi(strlit "scratch_alloc"))as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine(YGd _ ps b sh alloc_fee D _(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W);vm_compute;reflexivity.
Qed.
Definition push_fee:N:=Eval vm_compute in 2000+alloc_fee+(38+96*(32768/8+7)).
Print push_fee.
Theorem YlDl {F} (s:state 64 F)h:mapped s ->eval s(YlDb 16)=Some(ValWord h) ->w2n h<=1024 ->work s pushb push_fee.
Proof.
intros M Hh Le;rewrite push_shape.
refine(work_most s _ _ _(YNG s _ _ _ _(100+(alloc_fee+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as<-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
set(s1:=set_var _ _ s)in*;clearbody s1;clear Hh M s.
refine(work_most s1 _ _ _(YNG s1 _ _ _ _(alloc_fee+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V;clear V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
set(s2:=set_var _ _ s1)in*;clearbody s2;clear P1 M1 s1.
refine(work_most s2 _ _ _(flat_seq s2 _ _(alloc_fee+(38+96*(32768/8+7))+1200)200(work_most s2 _ _ _(flat_if s2 _ _ _(alloc_fee+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YlDP u _ _(YI _ _ _ _ Eu M2)_))_); [| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(work_most _ _ _ _(YlDI _)_);vm_compute;discriminate. }
intros w _ _;rewrite grow_shape.
refine(work_most s2 _ _ _(flat_seq s2 _ _ 100(alloc_fee+(38+96*(32768/8+7))+900) (YlDP s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as ->.
{ destruct Yktj as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2;[destruct(YlDj _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
clear Eu.
refine(work_most s2 _ _ _(YNG s2 _ _ _ _(alloc_fee+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 _.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in*;clearbody s3;clear P2 M2 s2.
refine(work_most s3 _ _ _(flat_seq s3 _ _ 100(alloc_fee+(38+96*(32768/8+7))+600) (YlDP s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu M3)as M4.
assert(P4:Ya u(strlit "sp")h).
{ destruct YlDi as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2.
- destruct(YlDO _ _ _ _ E2)as(v3&_& ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(work_most u _ _ _(flat_bind u _ _ _ _ _ alloc_fee((38+96*(32768/8+7))+500) (fun body ls rt En=>YlDk u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z _ Run.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YI _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in*;clearbody s6;clear Run P4 M4 z u.
assert(Arg:eval s6(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in P5;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite P5;reflexivity. }
assert(Small:w2n(h*n2w 32)%w<=32768).
{ rewrite<-(n2w_w2n h),word_mul_n2w,w2n_n2w;refine(N.le_trans _ _ _(N.Div0.mod_le _ _)_);lia. }
refine(work_most s6 _ _ _(flat_seq s6 _ _(100+(38+96*(32768/8+7)))200(work_most s6 _ _ _(flat_call s6 _ _ _(38+96*(32768/8+7)) (or_intror eq_refl)_)_) (fun x Ex=>YlDP x _ _(YI _ _ _ _ Ex M5)_))_); [|vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
intros b1 l1 r1 En;exact(copy_at s6 _ _ _ _ 32768 b1 l1 r1 M5 Arg Small ltac:(discriminate)En).
Qed.
End QdYX.
Module QdYY.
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
Import Qbt Qap QN QT QQ Qbf Qb4 Qaz.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Section Reference.
Context {F:Type}.
Variable prices:mlstring->option N.
Hypothesis Env:@Yds F prices.
Hypothesis Hashed:prices(strlit "node_hash_cached")=Some 3322741437916.
Hypothesis Fail:prices(strlit "mpt_fail")=Some 5.
Lemma body_at(s:state 64 F)f args body ls rt n:mapped s ->prices f=Some n ->QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body n.
Proof.
intros M H(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
exact(Env _ ps b sh n D H(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W).
Qed.
Lemma short(s:state 64 F)a b c w:mapped s ->eval s c=Some(ValWord w) ->w2n w<=32 ->YE(Call(Some(None,None))(strlit "memcpy")[a;b;c])<=100 ->Qb4.Ybr s(Call(Some(None,None))(strlit "memcpy")[a;b;c])1200.
Proof.
intros M C L S.
refine(QdYR.work_most s _ _ _(QOB.flat_call s _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_).
- intros body ls rt En;exact(QdYX.copy_at s a b c w 32 body ls rt M C L ltac:(discriminate)En).
- apply N.le_trans with(100+(38+96*(32/8+7)));[apply N.add_le_mono_r;exact S|vm_compute;discriminate].
Qed.
Lemma small(s:state 64 F)w:eval s(Cmp Lower(Var Local(strlit "rl")) (panLang.Const(n2w 32)))=Some(ValWord w) ->w<>n2w 0 ->exists n,eval s(Var Local(strlit "rl"))=Some(ValWord n) /\w2n n<=32.
Proof.
intros G Z;cbn[eval lookup_kvar]in G|-*.
destruct(FLOOKUP(locals s)(strlit "rl"))as[[[n]|x|x y]|]eqn:V;try discriminate G.
exists n;split;[reflexivity|].
assert(A:w=if word_lo n(n2w 32)then n2w 1 else n2w 0).
{ cbn[ValWord word_cmp]in G;destruct(word_lo n(n2w 32));injection G as<-;reflexivity. }
destruct(word_lo n(n2w 32))eqn:C;[|contradiction].
rewrite word_lo_w2n in C;apply N.ltb_lt in C;change(w2n n<32)in C;lia.
Qed.
Local Ltac quiet M:=apply QdYX.YlDP; [exact M|vm_compute;reflexivity].
Local Ltac chain s M a b:=refine(QdYR.work_most s _ _ _(QOB.flat_seq s _ _ a b _ _)_); [|let u:=fresh "u" in let E:=fresh "E" in intros u E;pose proof(YI _ _ _ _ E M)as MapNext|vm_compute;discriminate].
Local Ltac choose s n:=refine(QdYR.work_most s _ _ _(QdYV.flat_if s _ _ _ n _ _)_); [intros w G Z|intros|vm_compute;discriminate].
Local Ltac copy32 s M:=refine(QdYR.work_most s _ _ _(QOB.flat_seq s _ _ 1200 30 _ _)_); [refine(short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate|intros y Y;quiet(YI _ _ _ _ Y M)|vm_compute;discriminate].
Theorem YlDm: @Yb7 F YE(Yh guestFn_node_write_ref)3322741447916.
Proof.
intros s r t k M E Nt W.
enough(A:Qb4.Ybr s(Yh guestFn_node_write_ref)3322741447916)by exact(A r t k E Nt W).
unfold Yh,guestFn_node_write_ref;cbn[body].
chain s M 100 3322741447800;[quiet M|].
rename MapNext into M1.
chain u M1 1600 3322741446000.
- choose u 1500;[|quiet M1].
chain u M1 100 1300;[quiet M1|].
copy32 u0 MapNext.
- rename MapNext into M2.
chain u0 M2 100 3322741445800.
+choose u0 50;[|quiet M2].
refine(QdYR.work_most _ _ _ _(QOB.flat_call u0 _ _ _ 5(or_intror eq_refl)_)_); [intros;eapply body_at; [eassumption|first[exact Fail|exact Hashed]|eassumption]|vm_compute;discriminate].
+rename MapNext into M3.
refine(QdYR.work_most u1 _ _ _(QdYW.YNG u1 _ _ _ _ 3322741445700 _)_);[|vm_compute;discriminate].
intros rp R;refine(QdYR.work_most _ _ _ _(QdYW.YNG _ _ _ _ _ 3322741445600 _)_);[|vm_compute;discriminate].
intros rl L.
match goal with|-Qb4.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M3.
chain entry Me 1500 3322741444000.
*choose entry 1400;[|quiet Me].
destruct(small entry w G Z)as(n&N&Bound).
chain entry Me 1200 100;[refine(short entry _ _ _ n Me N Bound _);vm_compute;discriminate|quiet MapNext].
*rename MapNext into M4.
refine(QdYR.work_most _ _ _ _(QOB.flat_bind u2 _ _ _ _ _ 3322741437916 2000 _ _)_);[| |vm_compute;discriminate].
-- intros;eapply body_at; [eassumption|first[exact Fail|exact Hashed]|eassumption].
-- intros p ls rt v z En Run.
match goal with|-Qb4.Ybr ?st _ _=>set(last:=st)end.
assert(Ml:mapped last)by exact(YI _ _ _ _ Run M4).
chain last Ml 100 1500;[quiet Ml|].
copy32 u3 MapNext.
Qed.
End Reference.
End QdYY.
Module QdYZ.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ Qgb Qaf QiN Qbt Qp3 QQ Qap QnQ Qnj QbZ QbQ Qbf QlK QcL Qgf QdK4 QxM QdK9 QdKA QnU Qfb Qpn.
Open Scope N_scope.
Import Qx0.
Import QdYH QdYY.
Definition ref_price:N:=3322741447916.
Lemma YlDn F:@Yb7 F YE(Yh guestFn_node_write_ref)ref_price.
Proof.
refine(YlDm _(YlCT F)_ _);vm_compute;reflexivity.
Qed.
Definition short_table:=YNw|+ (strlit "node_write_ref",ref_price).
Lemma short_table_sound F:@Yds F(YaN short_table).
Proof.
exact(Ylu _ _ _ _ _ _(YlCT F)YlCU(YlDn F)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhA with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhA=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque short_table sharp_rows.
Theorem walk_row_work F:@Yb7 F YE YhA walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykba F _ _ _ _ B).
exact(Ylu _ _ _ _ _ _(short_table_sound F)finish_decl(Ykba F _ _ _(short_table_sound F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbGC.
Theorem sharp_walk_work {F} root(start:state 64 F):YbGG root start ->YbY root start(While Yix YhA)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yix YhA)st/\mapped st/\ ((~Yb0r Yix st/\j=0) \/exists ptr chain,Ykm st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbGD _ _ _ Layout);nia].
eapply(Yn7 YE Yix YhA inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0r Yix st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGD _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1k YhA eq_refl F _ _ Body).
- assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0r Yix u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGF;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbGC))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbGC))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbGC.
Theorem fill_covered:Yjy(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ykbc Ykbb));intros input ctxt s0 k(Env&Size).
refine(YVZ _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QdYZ.
Module QdYa.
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
Import QN Qaz QT QJ Qll QdYI QdYH QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition hash_rate:N:=110000000000.
Definition nothing(_:mlstring):option N:=None.
Definition hash_code:=Yh guestFn_node_hash_cached.
Definition hash_fee:N:=Eval vm_compute in match heap_quote hash_rate(YaN YNw)no_marks nothing hash_code with Some n=>n|None=>0 end.
Print hash_fee.
Lemma YlDo:heap_quote hash_rate(YaN YNw)no_marks nothing hash_code=Some hash_fee.
Proof. vm_compute;reflexivity. Qed.
Theorem hash_paid {F} root(start:state 64 F):paid hash_rate root start hash_code hash_fee.
Proof.
assert(Env:YhX root start(YaN YNw)).
{ intros f ps b sh n D P;apply Ydy;exact(YlCT F _ _ _ _ _ D P). }
refine(quote_marks hash_rate root start _ Env no_marks nothing _ _ _ _ YlDo).
- intros;discriminate.
- intros q m I;vm_compute in I;contradiction.
Qed.
End QdYa.
Module QdYb.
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
Import QN QQ Qaz QT QJ QmF QdYI QdYH QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYY QdYa.
Definition YlDp(p:prog 64):option N:=match p with|If(Cmp Lower _ _)_ _=>Some 1500|Call _ f _=>if bool_decide(f=strlit "memcpy")then Some 1200 else None|_=>None end.
Definition YlDq f:=if bool_decide(f=strlit "memcpy")then None else YaN YNw f.
Definition hash_only f:=if bool_decide(f=strlit "node_hash_cached")then Some hash_fee else None.
Definition ref_body:=Yh guestFn_node_write_ref.
Definition YlDr:N:=Eval vm_compute in match heap_quote hash_rate YlDq YlDp hash_only ref_body with Some n=>n|None=>0 end.
Print YlDr.
Lemma YlDs:heap_quote hash_rate YlDq YlDp hash_only ref_body=Some YlDr.
Proof. vm_compute;reflexivity. Qed.
Lemma YlDt:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(hash_code,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlDu:list(prog 64*N):= [(Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "dst");panLang.Const(n2w 1)];panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 24)]);panLang.Const(n2w 32)],1200); (If(Cmp Lower(Var Local(strlit "rl")) (panLang.Const(n2w 32))) (Seq(Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "dst");Var Local(strlit "rp");Var Local(strlit "rl")]) (panLang.Return(Var Local(strlit "rl"))))panLang.Skip,1500); (Call(Some(None,None))(strlit "memcpy")[Op asm.Add[Var Local(strlit "dst");panLang.Const(n2w 1)];Var Local(strlit "h");panLang.Const(n2w 32)],1200)].
Lemma YlDv:marked_regions YlDp ref_body=YlDu.
Proof. vm_compute;reflexivity. Qed.
Theorem YlDw {F} root(start:state 64 F):paid hash_rate root start ref_body YlDr.
Proof.
assert(Env:YhX root start YlDq).
{ intros f ps b sh n D P;unfold YlDq in P;destruct(bool_decide _)in P;[discriminate|].
apply Ydy;exact(YlCT F _ _ _ _ _ D P). }
refine(quote_marks hash_rate root start _ Env YlDp hash_only _ _ _ _ YlDs).
- intros f ps p sh n s D B R M;unfold hash_only in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite YlDt in D;injection D as _<- _.
exact(hash_paid root start s R M).
- intros q m I;rewrite YlDv in I;unfold YlDu in I.
destruct I as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-;intros s R M; (refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)_ M _);[vm_compute;reflexivity|]).
all:try solve[refine(short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate].
refine(QdYR.work_most s _ _ _(QdYV.flat_if s _ _ _ 1400 _ _)_);[|intros;apply QdYX.YlDP;[exact M|vm_compute;reflexivity]|vm_compute;discriminate].
intros w G Z;destruct(small s w G Z)as(n&N&Bound).
refine(QdYR.work_most s _ _ _(QOB.flat_seq s _ _ 1200 100 _ _)_).
+refine(short s _ _ _ n M N Bound _);vm_compute;discriminate.
+intros t E;apply QdYX.YlDP;[exact(YI _ _ _ _ E M)|vm_compute;reflexivity].
+vm_compute;discriminate.
Qed.
End QdYb.
Module QdYc.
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
Import QN QQ Qaz QT QJ QmF Qll QdYI QdYH QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYa QdYb QmX QdK9.
Definition finish_code:=Yh guestFn__node_rlp_finish.
Definition YlDx(p:prog 64):option N:=match p with|Dec i _ _ _=>if(bool_decide(i=strlit "j") ||bool_decide(i=strlit "i"))%bool then Some 0 else None|_=>None end.
Definition item i:=fst(List.nth i(marked_regions YlDx finish_code) (panLang.Skip,0)).
Definition reading:=item 0%nat.
Definition writing:=item 1%nat.
Definition YkNF:=match writing with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition row:=loop_part YkNF.
Definition ending:=match YkNF with Seq _ q=>q|_=>panLang.Skip end.
Definition stop:exp 64:=panLang.Const(n2w 16).
Definition write_guard:=below(strlit "j")stop.
Lemma YlDy:writing=Dec(strlit "j")One(panLang.Const(n2w 0))(Seq(While write_guard row)ending).
Proof. vm_compute;reflexivity. Qed.
Definition reference f:=if bool_decide(f=strlit "node_write_ref")then Some YlDr else None.
Definition quote p:=heap_quote hash_rate(YaN YNw)no_marks reference p.
Definition price_of p:=match quote p with Some m=>m|None=>0 end.
Definition row_fee:=Eval vm_compute in price_of row.
Definition YlDz:=Eval vm_compute in price_of ending.
Definition YlE0:=Eval vm_compute in YVi(panLang.Const(n2w 0)) (1+(scan_cost write_guard row row_fee 16+YlDz)).
Definition read_fee:=Eval vm_compute in match cell_body YNw reading with Some n=>n|None=>0 end.
Definition ranges(p:prog 64):option N:=match p with|Dec i _ _ _=>if bool_decide(i=strlit "j")then Some YlE0 else if bool_decide(i=strlit "i")then Some read_fee else None|_=>None end.
Definition YlE1:=Eval vm_compute in match heap_quote hash_rate(YaN YNw)ranges reference finish_code with Some n=>n|None=>0 end.
Eval vm_compute in(row_fee,YlDz,read_fee,YlE0,YlE1).
Lemma YIK:quote row=Some row_fee/\quote ending=Some YlDz/\ cell_body YNw reading=Some read_fee/\heap_quote hash_rate(YaN YNw)ranges reference finish_code=Some YlE1/\ marked_regions ranges finish_code=[(reading,read_fee);(writing,YlE0)] /\framed_stride(strlit "j")row=Some 1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlE2:paid hash_rate root start row row_fee ->paid hash_rate root start ending YlDz ->paid hash_rate root start writing YlE0.
Proof.
intros Row Last s R M;rewrite YlDy in R|-*;change YlE0 with(YVi(panLang.Const(n2w 0)) (1+(scan_cost write_guard row row_fee 16+YlDz)));apply pays_dec;intros v Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[eval]in Z;injection Z as<-.
apply pays_seq.
- pose proof YIK as(_&_&_&_&_&Step).
refine(counted_pays hash_rate root start _(strlit "j")stop row(n2w 16)row_fee 16 Step _ _ _ Step Row _ _ _ _ _).
+vm_compute;reflexivity.
+intros;reflexivity.
+intros;reflexivity.
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YAF.
+reflexivity.
+exact(N.le_refl 16).
- intros u Run;exact(Last u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
End Cost.
End QdYc.
Module QdYd.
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
Import QU QT Qb4 Qap QQ QN QbR QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ QuK Qqo Qbr Qi2 Qe4 QCo QmF QmX Qpu Qb4.
Local Opaque root_lookup.
Import Qll Qev Qda Qcv QbI Qch Qav Qfe Qfj QJ Qe7 Qap Qbr Qhz QaR Qbw QmF Qad Qax QgB QmX Qpu.
Local Opaque root_lookup.
  Definition depth:N:=8000000.
    Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(Yo8(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybr s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Yo8 gs<=n.
Lemma fits_other n gs key v:YaD4 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Yo8;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YsZ(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybr s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(Yps(fits(Yo8(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaB YE q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YE(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaR in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaB YE q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaB YE p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YE(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YE(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YE(While g body)+(YE(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaB YE body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(YaB YE(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg5 p)(excludes_site YmI YmR p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg5 p=true ->excludes_site YmI YmR p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/Yo8(globals s)=1+w2n Yy).
{ unfold Yo8;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yh2 p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Yo8 in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6w(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YsZ(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yeb _ _ _ _ _ _ _ _ YeA L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6x _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=Yo8(globals t)<=Yo8(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yps(fits(Yo8(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite YeA in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdX _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,Yo8;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yab p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n p));lia|].
destruct(N.ltb_spec(w2n Yy)(1+w2n Yy));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YI _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(Yqr _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YI _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Yo8(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:YhX root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>YiK(YE p)(heap_quote b) |DecCall _ _ f args b=>match bodies f with Some u=>YiK(YE p)(YnW(Some u)(heap_quote b))|None=>if grows f then YiK(YE p)(YnW(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>YiK 1(YnW(heap_quote a)(heap_quote b)) |If _ a b=>YiK(YE p)(Yyj N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YE p)else None|None=>None end else match bodies f with Some u=>Some(YE p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YM0 root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc; [|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
  Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:framed_stride i b=Some 1 ->L<2^63 -> (forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) -> (forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->paid C root start b row ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkLQ st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(YasX _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End QdYd.
Module QdYe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Import panLang.
Import Qev Qa1 Qbw Qbr QQ QT QaB QJ Qi4 QaA.
Import Ast.
Import Q6r QpG Qpo Qa7q.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT Qa1 QU QaM QJ QaB QQ Qbr.
Import Parameters SourceSemantics.
Import Qi4 Qad Qax ProtectedGlobal Qbr.
Import Q7Z QWD Qa6 Qgn QfR Qar QaA QtJ QbL QbY Qbb Qrl QaO Qa7x Qa7w Qa81 Q6r.
Import alignment.
Import Qa86 Qa7r QpG Qs4 Qqg QeZ QaP Qbw Qoa Q1e Qa8Y Qa87 Qar Qa8Z Qa82 QU.
Import SourceSemantics.
Import Qxs Qa8c Qa8f Qa8v Qa8n Qqg Qs4 QpG.
Import Qa8g QnU QrW.
Import Qa7r Qa8K Qa8o Qa8M Qa8x Qa90 Qaeu Qa8P Qa8L Qa7w Qpo Qa7q Q6r Qax Qev QdYd.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qhz.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbFT.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->evaluate(Y6p,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold YvT in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbFF(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(Yo8(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YI _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbFU in Run;pose proof(alloc_takes(strlit "buf")One YbFT buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbH3 entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcU s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=Ym1 n f.
Proof. unfold Ym1;destruct(YbHb n f)eqn:B;[lia|]. pose proof(YbHa n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->YoF s value vlen vf ->eval s(YiO 48)=Some(ValWord value) ->eval s(YiO 56)=Some(ValWord vlen) -> (forall a,YbI3 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=Ym1 clen cf+Ym1 vlen vf ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbIP _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbIP _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Ym1 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->YoF s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(YiO 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y2c frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (YS8 child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Ym1 clen cf+w2n(YYU child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(Ym1 clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40(n2w(Ym1 clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Ym1 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[Yu5 evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YHU,entry)=(None,mid))in Ext.
assert(Fe:eval entry(YiO 48)=eval s(YiO 48))by(apply(YOA s entry node 48 Node Ne);reflexivity).
destruct(YbKS entry mid(Ym1 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y0s entry child=YYU child tag len)by(unfold Y0s,YbJc,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YHU=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YHU Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[Yu5 evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YI _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJp child tag len in let sz:=Y9D width 0 16 in mapped s ->YaI s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Ym1 vlen vf+9<dimword 64 ->eval s(YiO 160)=Some(ValWord value) ->eval s(YiO 168)=Some(ValWord vlen) ->YoF s value vlen vf -> (forall m,holds frame m ->forall a,YbK1 node value vlen a ->m a=memory s a) ->Y2c frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJs frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiA(cells frame)(YnO(w2n st)200) ->YiA(cells frame)(YnO(w2n pad)136) -> (forall i,i<16 ->YS8(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+Ym1 vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YvM s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YvM st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(Yu5 2 YHU)(Seq(Yu5 3 YIo)Y6p),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 2 YHU)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YvT(n2w 0)).
{ unfold entry,Ya,YvT;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[Yu5 evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdA _ _ _ _ _(fun a b v R=>Ytb(Yu5 3 YIo)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[Yu5 evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YIo,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(YiO i)=eval s(YiO i))by(intro;apply(YOA s entry node i Node Ne);reflexivity).
pose proof(YbKH entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKI entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YIo eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YIo eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(YiO i)=eval s(YiO i))by(intro;apply(YOA s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:YoF mid value vlen vf)by(apply(Y1z s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YI _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->YbIU s fr node ->evaluate(YyK,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbH8 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKW s fr node ->evaluate(YyK,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKV(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKU;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Ykm s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKd s fr node ->evaluate(YyK,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbI5 _ _ _ _ _ _ _ _ _ _ YbH8 L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(YiO i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold YiO;cbn[eval];rewrite(Ybg entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK5(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbK7 _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbK6 _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdOk root start ->mapped u ->reached root start YXM u ->Ykm u sp(fr::rest) ->evaluate(YyK,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]); [exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdYe.
Module QdYf.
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
Import QT QU QN Qbb QaZ Qar QQ QgE.
Import alist.
Import QaB QJ QU QaZ Qgb Qaf QQ Qap Qaz Qnj QxN Qb4 QbZ Qbr QlK Qgf QdK4 QdK9 QnU Qfb.
Import panSem.
Import QN QU Qbr QQ QT QaB QlK Qph QJ Qap Qa7e Qaf QaM.
Import QnU Qa8P Qar.
Import panProps.
Import QgE Qao Qbb QaZ QlK Qdb Qa6 Qgb.
Import Parameters.
Import Qt4.
Import ProtectedGlobal QnU Qa2.
Import Qar Qx0 QdYH QdK9 Qa8P Qa8L Qtt Qa8O Qa7s Qph QxN Qaeu QaJH Qmv QdYd QdYe.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition nd_e:exp 64:=match YhA with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match YhA with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:YhA=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq Yrf YXM)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table Yrf with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YKR with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table Yrf=Some scan_price/\cell_body walk_table YKR=Some push_price/\ arena_check grows Yrf=true/\arena_check grows YKR=true/\arena_check grows YcAR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YE YXM+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows YhA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price YhA Yrf nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Ybr(set_var k v s)q n) ->Ybr s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Ypt k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->Ybr s p b ->Ybr s(If e p q)(YE(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite YaR in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?YaR in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaB YE p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold YiK in K;cbn[option_map]in K;assert(Eq:k=YE(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIa root start.
Hypothesis Sites:YdOk root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start YhA s ->mapped s ->YZ s ->Ykm s sp(q::rest) ->evaluate(YhA,s)=(None,t) ->source_work YE YhA s=Some k ->exists next after,Ykm t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown YhA s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(YdW _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(YdW _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yg4 _ _ _ Tag)as(kd& ->).
destruct(YdW _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdW _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya2 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry Ybx q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Ykm entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start YXM mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbIY entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YI _ _ _ _ Scan Me)as Mm.
pose proof(grown Yrf entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcU s _ _))with(room last)in Mono|-*.
destruct(YbIZ entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold YXM in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb74)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-   pose proof(YbIS mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbIb;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya2 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcAR fin last None G3(YI _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-   assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,Ykm last next(new::q::rest)).
{ destruct(YbG6 entry mid Yrf _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbN _ _(YbK _ 4)Yrf(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbGJ mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbIb;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:Ybr s YhA push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply YxV;[exact(fun r1 t1 k1 E1 N1 W1=>Ykba F _ _ _(Ykbg F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(Yrf,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold YXM;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>Ykba F _ _ _(Ykbg F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdYf.
Module QdYg.
Import QnU.
Import QgV QmJ.
Import Qaeu SiteTracker QT Qab QQ.
Import Qqm Qbq QaX Qa4 QaR Qcu QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qex Qa3 QaH.
Import QT QN QQ Qar Qa4 QaMt QJ QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qar QQ Qad.
Import alist.
Import QJ Qgb QiN QQ Qap QbR Qaz Qnj QbZ QlK Qgf QdK4 QdK9 QnU Qfb.
Import panSem.
Import Qad QN Qev QQ QT QlK QJ QiN Qap Qa7e QaM.
Import QnU Qa8P Qar Qo4.
Import panProps.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar Qx0 QdYH QdK9 Qa8P Qo4 Qaeu QdYf QfR Qvm QdYd.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rate:N:=10000000000000.
Local Opaque walk_table YhA.
Fixpoint straight(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Seq x y|If _ x y=>straight x&&straight y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|While _ b=>straight b|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBc _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st ->E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as<- _;exact I].
destruct(negb _);[|injection E as<- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as<- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+destruct out;try contradiction;injection E as<- _;exact I.
+pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight YhA=true/\straight(While Yix YhA)=true.
Proof. Local Transparent YhA. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YhA.
  Lemma arena_gap {F} (s u:state 64 F):YZ s ->YZ u ->room u+2<=room s ->room u+8<=room s.
Proof.
intros(p&f&g&(P&_)&_&L&_&_&_&A&_) (q&h&i&(Q&_)&_&U&_&_&_&B&_).
apply aligned_iff in A;apply aligned_iff in B.
change(w2n p mod 8=0)in A;change(w2n q mod 8=0)in B.
change(w2n p<=w2n Yy)in L;change(w2n q<=w2n Yy)in U.
unfold room,lift,Yo8;rewrite P,Q;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)L),(proj2(N.leb_le _ _)U).
rewrite(proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n p))), (proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n q))).
pose proof(N.div_mod(w2n p)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n q)8 ltac:(discriminate));lia.
Qed.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YE(While Yix YhA)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yix.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIa root start.
Hypothesis Sites:YdOk root start.
Hypothesis Size:YbGG root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:Ykm s sp frames ->eval s Yix=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Yix.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Yix YvF eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:Ykm s sp[] ->eval s Yix=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Yix YvF eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Yix.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s sp frames ->evaluate(While Yix YhA,s)=(None,t) ->source_work YE(While Yix YhA)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yix)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhA,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaB YE YhA(dec_clock s))as[j J].
rewrite<-?YaR,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YhA P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykp]in W;destruct(YaB YE(While Yix YhA)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbHF(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHF(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YiK YnW Yyj]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s q[q] ->pays rate s(While Yix YhA)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdYg.
Module QdYh.
Import QnU.
Import QgV QmJ.
Import Qaeu SiteTracker QT Qab QQ.
Import Qqm Qbq QaX Qa4 QaR Qcu QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qex Qa3 QaH.
Import QT QN QQ Qar Qa4 QaMt QJ QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qar QQ.
Import alist.
Import QJ Qgb QiN QQ Qap QbR Qaz Qnj QbZ QlK Qgf QdK4 QdK9 QnU Qfb.
Import panSem.
Import QN QQ QT QlK QJ QiN Qap Qa7e QaM.
Import QnU Qa8P Qar Qo4.
Import panProps.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar Qx0 QdYH QdK9 Qa8P Qo4 Qaeu QdYf QfR Qvm QdYd.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdYg QdYZ.
Definition rate:N:=7000000000000.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yix.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIa root start.
Hypothesis Sites:YdOk root start.
Hypothesis Size:YbGG root start.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s sp frames ->evaluate(While Yix YhA,s)=(None,t) ->source_work YE(While Yix YhA)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yix)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhA,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaB YE YhA(dec_clock s))as[j J].
rewrite<-?YaR,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YhA P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykp]in W;destruct(YaB YE(While Yix YhA)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbHF(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHF(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
pose proof(QdYZ.walk_row_work F(dec_clock s)None u j M B ltac:(discriminate)J)as Bill.
assert(Kq:k=4+(j+h))by(cbn[option_map YiK YnW Yyj]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s q[q] ->pays rate s(While Yix YhA)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdYh.
Module QdYi.
Import QnU Qaet.
Import QahB QafX Qafb.
Import QafD QgV QmJ QafE QafW.
Import Qaeu SiteTracker QT Qab QQ Qaw Qah.
Import QcK Qy8 QcL Qqm Qbq QaX Qf2 Qa4 QaR Qcu QG QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QahB QDa.
Import Qaql QafE Qex QfF Qa3 QaH.
Import QT QN QQ Qah Qaw Qar Qa4 QaMt QJ QG QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QEl.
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
Import QT QN Qbb Qar QQ.
Import alist.
Import QJ Qgb QiN QQ Qaz Qnj QbZ Qa6Q QlK QG QcK QcL Qgf QdK4 QdK9 QnU Qfb Qaw Qah.
Import panSem.
Import QN QQ QT QlK QJ QiN Qa7e QG QaM.
Import Qaer QnU Qa8P QrC Qar.
Import panProps.
Import Qao Qbb QlK Qje Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar Qx0 QdK9 Qa8P Qaet Qaer Qaeu QrC Qa6Q QfR.
Import Qll QmF QdYh QdYd.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdOk QG.entry_call start/\YbIa QG.entry_call start/\YbGG QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLN)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs2 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydx5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQ8(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7Q start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQs input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQ5 start M B Sites)as Fill;pose proof(YdOl QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdOj start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YDU with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YDU=Seq(While Yix YhA)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YDU,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ybk _ _ _(Yad _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YDU tail_price).
{ intros s R M;destruct(YdOS start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb25 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdYi.
Module QdYj.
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
Import QN QQ Qaz QT QJ Qll QdYI QdYH.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYa QdYb QdK9 QdYc.
Section Price.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlE3 f ps p sh n s:FLOOKUP Yi f=Some(ps,(p,sh)) ->reference f=Some n ->reached root start p s ->mapped s ->pays hash_rate s p n.
Proof.
intros D B R M;unfold reference in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite YlCU in D;injection D as _<- _.
exact(YlDw root start s R M).
Qed.
Lemma priced p n:quote p=Some n ->paid hash_rate root start p n.
Proof.
intros Q;refine(quote_marks hash_rate root start _ _ no_marks reference YlE3 _ _ _ Q).
- intros f ps b sh k D P;apply Ydy;exact(YlCT F _ _ _ _ _ D P).
- intros q m I;rewrite QdYi.no_regions in I;contradiction.
Qed.
Theorem finish_paid:paid hash_rate root start finish_code YlE1.
Proof.
destruct YIK as(R&T&Read&Price&Parts&Step).
refine(quote_marks hash_rate root start _ _ ranges reference YlE3 _ _ _ Price).
- intros f ps b sh k D P;apply Ydy;exact(YlCT F _ _ _ _ _ D P).
- intros q m I;rewrite Parts in I;destruct I as[Eq|[Eq|[]]];injection Eq as<- <-.
+intros s _ M;refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)_ M _);[vm_compute;reflexivity|].
intros r t k;exact(Ykba F _ _ _(YlCT F)Read s r t k M).
+exact(YlE2 root start(priced _ _ R)(priced _ _ T)).
Qed.
End Price.
End QdYj.
Module QdYk.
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
Import QN Qaz QT QJ QmF QdYI QdYH QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYa QdK9 QdYc.
Import QdYj QlK Qa7s Qph Qx0 QdYK.
Definition YlE4(p:prog 64):option N:=match p with|If(Cmp Equal _ _)_ _=>Some scan_price|DecCall _ _ _ _ _=>Some push_price|_=>None end.
Definition YlE5 f:=if bool_decide(f=strlit "_node_rlp_finish")then Some YlE1 else None.
Definition row_fee:=Eval vm_compute in match heap_quote hash_rate(YaN YNw)YlE4 YlE5 YhA with Some n=>n|None=>0 end.
Print row_fee.
Lemma YlE6:heap_quote hash_rate(YaN YNw)YlE4 YlE5 YhA=Some row_fee/\ marked_regions YlE4 YhA=[(Yrf,scan_price);(YKR,push_price)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem row_paid {F} root(start:state 64 F):paid hash_rate root start YhA row_fee.
Proof.
destruct YlE6 as(Price&Marks).
refine(quote_marks hash_rate root start _ _ YlE4 YlE5 _ _ _ _ Price).
- intros f ps b sh k D P;apply Ydy;exact(YlCT F _ _ _ _ _ D P).
- intros f ps p sh n s D B R M;unfold YlE5 in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite finish_decl in D;injection D as _<- _.
exact(finish_paid root start s R M).
- intros q m I;rewrite Marks in I;destruct arms_checked as(Scan&Push&G1&G2&G3).
destruct I as[Eq|[Eq|[]]];injection Eq as<- <-;intros s _ M.
+refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)G1 M _).
intros r t k;exact(Ykba F _ _ _(Ykbg F)Scan s r t k M).
+refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)G2 M _).
intros r t k;exact(Ykba F _ _ _(Ykbg F)Push s r t k M).
Qed.
End QdYk.
Module QdYl.
Import QnU.
Import QgV QmJ.
Import Qaeu SiteTracker QT Qab QQ.
Import Qqm Qbq QaX Qa4 QaR Qcu QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qex Qa3 QaH.
Import QT QN QQ Qar Qa4 QaMt QJ QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qar QQ.
Import alist.
Import QJ Qgb QiN QQ Qap QbR Qaz Qnj QbZ QlK Qgf QdK4 QdK9 QnU Qfb.
Import panSem.
Import QN QQ QT QlK QJ QiN Qap Qa7e QaM.
Import QnU Qa8P Qar Qo4.
Import panProps.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar QdK9 Qa8P Qo4 Qaeu QdYK QfR Qvm QdYI.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdYL QdYa QdYk.
Definition rate:N:=1600000000000.
Lemma rate_checked:row_fee+push_row+8+8*hash_rate<=8*rate/\ row_fee+A*YbGB scratchEnd+hash_rate*depth<=rate*depth/\hash_rate<=rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque row_fee push_row hash_rate rate depth Yix YbGB scratchEnd.
  Lemma YlE7 {F} (s:state 64 F)sp frames:Ykm s sp frames ->N.of_nat(List.length frames)<=YbGB scratchEnd.
Proof.
Local Transparent YbGB.
intros(_&Low&_&Chain);pose proof(YbGA _ _ _ Chain).
unfold YbGB;apply N.div_le_lower_bound;[discriminate|lia].
Qed.
Local Opaque YbGB.
Lemma reserve {F} (s:state 64 F)sp frames:Ykm s sp frames ->row_fee+A*N.of_nat(List.length frames)+hash_rate*room s<=rate*room s.
Proof.
intros P;destruct rate_checked as(_&R&H).
pose proof(YlE7 s sp frames P)as Le.
assert(B:depth<=room s)by(unfold room;lia).
pose proof(N.mul_le_mono_l _ _ A Le);nia.
Qed.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIa root start.
Hypothesis Sites:YdOk root start.
Lemma walk_total:forall c(s t:state 64 F)sp frames k r,clock s=c ->reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s sp frames ->evaluate(While Yix YhA,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While Yix YhA)s=Some k ->k+left rate r t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&High).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k r Ck Here M Ar Packed E Nt W.
pose proof(reserve s sp frames Packed)as Hold.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yix)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<- <-;cbn[left List.length N.of_nat];lia. }
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhA,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaB YE YhA(dec_clock s))as[j J].
rewrite<-?YaR,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
pose proof(row_paid root start(dec_clock s)Inside M res u j B)as Paid.
change(room(dec_clock s))with(room s)in Paid.
destruct res as[res|].
{ pose proof(straight_sound YhA(proj1 walk_plain)_ _ _ B)as Bad.
destruct res;try contradiction;injection E as<- <-;specialize(Paid Nt J);cbn[Ykp YiK YnW Yyj option_map]in W;assert(Kq:k=4+(j+0))by congruence;cbn[left]in*;lia. }
specialize(Paid ltac:(discriminate)J);cbn[left]in Paid.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykp]in W;destruct(YaB YE(While Yix YhA)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h r eq_refl Next(YI _ _ _ _ B M) (YbHF(dec_clock s)u None M Ar B Logic.I)New E Nt H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHF(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YiK YnW Yyj]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykm s q[q] ->pays rate s(While Yix YhA)4.
Proof.
intros Here M Ar Packed r t k E Nt W.
pose proof(walk_total _ s t q[q]k r eq_refl Here M Ar Packed E Nt W);lia.
Qed.
End Loop.
End QdYl.
Module QdYm.
Import QnU Qaet.
Import QahB QafX Qafb.
Import QafD QgV QmJ QafE QafW.
Import Qaeu SiteTracker QT Qab QQ Qaw Qah.
Import QcK Qy8 QcL Qqm Qbq QaX Qf2 Qa4 QaR Qcu QG QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QahB QDa.
Import Qaql QafE Qex QfF Qa3 QaH.
Import QT QN QQ Qah Qaw Qar Qa4 QaMt QJ QG QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QEl.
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
Import QT QN Qbb Qar QQ.
Import alist.
Import QJ Qgb QiN QQ Qaz Qnj QbZ Qa6Q QlK QG QcK QcL Qgf QdK4 QdK9 QnU Qfb Qaw Qah.
Import panSem.
Import QN QQ QT QlK QJ QiN Qa7e QG QaM.
Import Qaer QnU Qa8P QrC Qar.
Import panProps.
Import Qao Qbb QlK Qje Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar Qx0 QdK9 Qa8P Qaet Qaer Qaeu QrC Qa6Q QfR.
Import Qll QmF QdYl QdYI.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdOk QG.entry_call start/\YbIa QG.entry_call start/\YbGG QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLN)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs2 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydx5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQ8(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7Q start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQs input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQ5 start M B Sites)as Fill;pose proof(YdOl QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdOj start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition rate:N:=1600000000000.
Lemma YlE8 {F} (s:state 64 F)p:pays QdYl.rate s p 4 ->pays rate s p 4.
Proof.
intros P r t k E Nt W;pose proof(P r t k E Nt W)as X.
assert(T:4<QdYl.rate/\ QdYl.rate<=rate)by(vm_compute;split;[reflexivity|discriminate]).
destruct r as[r|];[destruct r|];cbn[left]in X|-*;try nia;assert(B:room t<=room s)by nia;nia.
Qed.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YDU with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YDU=Seq(While Yix YhA)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YDU,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ybk _ _ _(Yad _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YDU tail_price).
{ intros s R M;destruct(YdOS start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[apply YlE8;exact(walk_pays QG.entry_call start Protect Sites s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb25 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
Print root_paid.
End QdYm.
Module QdYn.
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
Import QU QT Qb4 QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo QiD QxN Qb4 Qll Qev QJ Qe7 Qhz QaR QmF Qpu QdYI Qa6Q.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Lemma work_more {F}(s:state 64 F)p a b:Ybr s p a ->a<=b ->Ybr s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YVi(count_word "sw") (YVi zero(1+((scan_cost(below(strlit "i") (var "cap"))Ytf r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(Yb6w(globals s))as H;destruct(_<? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(Yh guestFn_mpt_root)z ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
pose proof Yb27 as D0;revert D0 P;generalize(Yh guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _<- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLb) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)Ytf) (fun r1=>bind(region_quote no_marks no_loops callee YCi) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YPG) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYZ root start L.
Hypothesis Env:YhX root start callee.
Hypothesis Wit:YbY root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row Ytf YCi account_row YkLb YkLe YPG scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkLa(YkLi r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkLi;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YKc _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(YXJ "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YMq;[discriminate|apply YAF].
+exact(YAF _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YI _ _ _ _ Run M)(YkLh u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkLb t ->paid C root start YVU(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkLa(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YAF.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start Ytf r1 ->YbY root start YCi r3 ->YbY root start account_row r4 ->YbY root start YPG e ->YbY root start YGB(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybr s YGB(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSB root start);[exact R|];intros v V R1.
pose proof(YKc _ _ _ _ _ Tab Slot V)as ->.
apply(YSB root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YMq;[discriminate|apply YAF]).
rewrite E2 in R2|-*.
apply YxV.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")Ytf pos r1 L _ small _ _ _ Row1 _ M(YAF _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YXJ "cap" Ytf pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkLR(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkLS;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YMq;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2j;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YCi YkLX pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(YXJ "cap" YCi pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YAF|apply YMq;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSB root start);[exact R6|];intros av AV R7.
pose proof(YKc _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2j;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YPG apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(YXJ "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YAF|apply YMq;[discriminate|apply YAF]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
Local Opaque region_quote heap_quote YGB YVU mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:marked_regions(mark_at "pass" a)Ytf=[(YVU,a)] /\ marked_regions(mark_at "cap" b)replay=[(YGB,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->YbY root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YM0 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YVU(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start Ytf r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YM0 root start _ _ replay n Env _ Q);apply YRW;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdYn.
Module QdYo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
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
Import QuK Qqo Qi2 Qe4 QCo Qll QJ Qe7 Qap Qhz QaR Qpu.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBk QcM QAB QDw QdKa QBh QzV QdXT.
Import QdX QhP QsA Qpi Qaz.
Import finite_map.
Lemma YlE9 {F} f cost P(s:state 64 F)vs body ls sh k r t: @spec_ok F f(QhP.priced cost P) ->mapped s ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YE body(set_locals ls(dec_clock s))=Some k ->k<=cost vs/\ match r with Some(panSem.Return v)=>P vs v|_=>True end.
Proof.
intros Tp M L Run Nt K.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
assert(Shapes:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
specialize(Tp ps b ret D(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s)) {|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|} vs(fun n=>n<=cost vs) (fun v _ n=>n<=cost vs/\P vs v)M(conj eq_refl(fun x=>eq_refl))eq_refl Shapes(conj(fun _ H=>H) (fun _ _ _ H A=>conj H A))r t k Run Nt K).
destruct r as[[]|];try solve[split;auto].
destruct Tp as(w&_&T);exact T.
Qed.
End QdYo.
Module QdYp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QN QQ Qap QJ Qb4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdX QsA Qpi Qaz.
Import finite_map.
Import QdYo QU QT QN.
Import List.
Import extra.
Import ListNotations.
Lemma YlEA {F} (s:state 64 F)args body ls rt v z j:mapped s ->QJ.entry_call s(strlit "u256_to_be_min")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YE body(set_locals ls(dec_clock s))=Some j ->YEP 0 32 v.
Proof.
intros M(vs&_&L&_)E W;rewrite(proj1 M)in L.
exact(proj2(YlE9 _ _ _ _ _ _ _ _ _ _ _(Yhx6 F)M L E ltac:(discriminate)W)).
Qed.
Lemma YlEB {F} (s:state 64 F)x y name body ls rt n:mapped s ->Ya s name n ->w2n n<=32 ->QJ.entry_call s(strlit "rlp_encode_bytes") [x;y;Var Local name]body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body 1440.
Proof.
intros M N B(vs&A&L&_)r t k E Nt W;rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A.
assert(Shape:exists a b,vs=[a;b;ValWord n]).
{ revert A;generalize(eval s x),(eval s y);intros[a|][b|]Q;try discriminate Q;injection Q as<-;eauto. }
destruct Shape as(a&b& ->).
pose proof(proj1(YlE9 _ _ _ _ _ _ _ _ _ _ _(Yhwn F)M L E Nt W))as H.
change(k<=YsB(w2n n))in H;unfold YsB in H;lia.
Qed.
End QdYp.
Module QdYq.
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
Import QT Qb4 Qap QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo Qb4 Qll QJ Qe7 Qap Qhz QaR QmF Qpu QdYo Qpi QdYI QdYn QcM QAB QDw QdYp QsA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Opaque root_lookup.
  Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall body ls rt v z j,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YE body(set_locals ls(dec_clock s))=Some j ->PostV v) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->mapped s ->pays C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaB YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
End WithPost.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition mslot n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min")then Some n else None|_=>None end.
Definition hot_slot:=fst(List.hd(panLang.Skip,0) (marked_regions(mslot 0)slot_row)).
Definition enc_slot:=YkLU 1 hot_slot.
Definition make_slot:=YkLU 1 enc_slot.
Definition copy_slot:=YkLU 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[]end.
Definition enc_target:=match enc_slot with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition enc_source:=match enc_slot with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma slot_shapes:hot_slot=DecCall(strlit "n")One(strlit "u256_to_be_min")min_args enc_slot/\ enc_slot=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot/\ make_slot=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions(mslot n)slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=YE make_slot+(84+(b-C*40)).
Definition enc_fee C b:=YE enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=YE hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:YhX root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot(slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1&E2&E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C(YEP 0 32) (strlit "n")One(strlit "u256_to_be_min")min_args enc_slot s 10000(enc_fee C b)0 _(grows_takes s(strlit "u256_to_be_min")min_args M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(YlEA s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot u 1440(make_fee C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+intros body ls rt En;exact(YlEB u enc_target enc_source(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YAF) (proj2 Post)En).
+intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot m 84 b 40 _(args_take m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
*intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
*intros last t val ->Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End QdYq.
Module QdYr.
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
Import QT Qap QQ QN QbZ.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo Qll QJ Qe7 Qap Qhz QaR QmF Qpu QdYI QdYn QcM QAi QBt QAB QDw QdYq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma mpt_code:YTY "mpt_from_witness" mpt_in.
Proof. unfold YTY;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)Ytf)).
Definition funding_tail:=YkLU 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)Ytf=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YVU,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YE funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYZ root start L.
Hypothesis Env:YhX root start callee.
Hypothesis Wit:YbY root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(Yxs _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Definition low_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLb) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)Ytf) (fun r1=>bind(region_quote no_marks no_loops callee YCi) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YPG) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYZ root start L.
Hypothesis Env:YhX root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:YbY root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->YbY root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YM0 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YVU(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start Ytf r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YM0 root start _ _ replay n Env _ Q);apply YRW;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdYr.
Module QdYs.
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
Import QT QbZ.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 Qev QJ Qe7 QaO Qhz QaR Qad Qpu Qc6.
Import Classical.
Import QcM Qad QDw.
Import List.
Import QcM QdYI.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:Yd8 C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le&Heap).
assert(Up:Qc6.room s+depth<=room s)by(unfold Qc6.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=Qc6.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low&H);destruct(YkVL low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(Yvq t hq Hq Hi)as Eq;unfold Qc6.room,room,lift in*;destruct(N.ltb_spec(w2n Yy)(Yo8(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in*;rewrite(Low eq_refl);nia.
Qed.
End QdYs.
Module QdYt.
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
Import QJ QuK Qqo Qi2 Qe4 QCo Qpu.
Local Opaque root_lookup.
Import QJ Qe7 Qap Qhz QaR Qpu.
Local Opaque root_lookup.
Definition YlEC(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0%N|_=>extra end.
Section Step.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Definition YlED(price:mlstring->option N):=forall f ps p sh a,FLOOKUP Yi f=Some(ps,(p,sh)) ->price f=Some a ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=a+YlEC r extra.
Lemma YlEE price:YhX root start price ->YlED price.
Proof.
intros P f ps p sh a D A s r t k R M E Nt W.
exact(N.le_trans _ _ _(P _ _ _ _ _ D A _ _ _ _ R M E Nt W)(N.le_add_r _ _)).
Qed.
Definition fast_price(name:mlstring)(n:N)(price:mlstring->option N)(f:mlstring):=if bool_decide(f=name)then Some n else price f.
Lemma YlEF price:YlED price ->forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YE body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Proof.
intros Env p s f args body ls rt a R M Cu Step(vs&_&L&_).
rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh a D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
End Step.
End QdYt.
Module QdYu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z QgE Qa0X QaB Qa18 Qa6 Qa1D QdXl QdXk.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
Definition tally bytes fs mode:=48*bytes+439*chain_work fs+pending mode+221.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+875<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 1096;change(pending 1)with 875;destruct f;cbn[chain_work Ya9x];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybx root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybx root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\ tally(residual hp')fs' mode+875<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybx root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 875;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdYu.
Module QdYv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8u Q9h.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E QgE Qa0X Qa19 QfR Qa1J QdYu QdXk.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaI s hp fp sp/\ rank=48*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysi s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysi s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank+221<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFv s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHt s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[chain_work Ya9x];change(pending 0)with 0;try change(pending 2)with 1096;lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHp in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysi s hp fp sp root fs mode ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank+due mode<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoQ in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(due 2)with 221;change(pending 2)with 1096;try change(pending 1)with 875;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(48*residual hp);split;[unfold tally;change(due 0)with 221;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG3 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHj s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yab hp(n2w 56)))fs 0);split;[unfold tally,residual;cbn[chain_work Ya9x];change(due 0)with 221;lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split].
Qed.
End QdYv.
Module QdYw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qxt Qa0N Qa0K QU QAa Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qo3 QU QT QN.
Import QaN QaB QAa QQ Qa0O Qa0N Qxt Qa0F QcZ Qaj Qbt Qap Qaz QbZ Qbf Qa0K.
Import QsC Qa0H Qa0P Qa0Q Qa0R QeR Qmv Qb4.
Import list.
Import QdX QhP Qs1 QdIj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition walk_rank base limit pos(ends:list(word 64)):=47+624*Ykw(w2n base) (Ymj base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Ytd s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YrK pos ->Ymj base pos<x ->x<=limit ->1+Ykw(w2n base)x limit<=Ykw(w2n base) (Ymj base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkO7 base(pos-base)%w B)as S0;fold(Ymj base pos)in S0.
pose proof(YkO6(w2n base) (Ymj base pos) (Ymj base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(Y2R(w2n base)x limit(Ymj base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ytd s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya76,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya78 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Ytd;subst t.
assert(Hfloor:Ya79 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ytd s base limit pos finish top floor ends ->pos=finish ->evaluate(Ya7D,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3s _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Ytd;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Ytd s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YYn h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YDV(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8c,s)=(None,t) ->exists pos' finish' top' floor' ends',Ytd t base limit pos' finish' top' floor' ends' /\ Ymj base pos<Ymj base pos' /\ Ymj base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5d _ _ _ _ _ _ _ stack)as U.
destruct(Ya5f _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5c _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8c)in E;cbn[Ya8c evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y7g,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMo _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YDV in fit;split;[lia|split;lia]].
unfold Ytd,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y7g,s)=(None,t))in E.
destruct(Ya8b s t base limit pos finish top floor ends _ _ M ltac:(unfold Ytd;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YDV in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YrK p.
Proof.
intros M L ->E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
destruct(YaB YE(Yh guestFn_rlp_item_header) (set_locals(FEMPTY|++ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YrK p)M(YEl F _)eq_refl eq_refl(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w&_&B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends:mapped s ->Ytd s base limit pos finish top floor ends ->evaluate(Ya8r,s)=(None,t) ->exists n,n+577<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8u in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8R _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
assert(Read:YrK pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(Ya8q _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YYn h len flag) (set_locals(locals s)z))in*.
destruct(YdW _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8s local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdW _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Ytd s3 base limit pos finish top floor ends).
{ unfold Ytd,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya79 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7G;[repeat split;discriminate|]);exact post.
Qed.
Import QaR.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaB charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaR,J in W.
destruct res as[res|];[destruct res|];cbn[Ykp]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(YaB charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdXu.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Ytd s base limit pos pos top floor ends ->evaluate(snd Yo2,s)=(r,t) ->r<>Some TimeOut ->source_work YE(snd Yo2)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8x,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8x,YaR in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Ya7D,s)=(r,t))in Run.
change(YiK 4(work_layer YE(source_work YE)Ya7D s)=Some k)in W.
rewrite<-YaR in W.
destruct(YaB YE Ya7D s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Ydp((fun _=>None))Ya7D=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(Yeg(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb7 F YE(snd Yo2)573 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst Yo2) (snd Yo2),s)=(r,t) ->r<>Some TimeOut ->source_work YE(While(fst Yo2) (snd Yo2))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YE(fst Yo2) (snd Yo2) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YE(While(fst Yo2) (snd Yo2)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya90 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YrK pos))as[In|Bad].
+assert(L:Ymj base pos<Ymj base finish).
{ assert(N:Ymj base pos<>Ymj base finish).
{ unfold Ymj;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5d _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8w(snd Yo2)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Ytd(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8x,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+624*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb7 F YE(snd Yo2)573 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybr s(Yh guestFn__rlp_validate_items_body) (walk_cost 573(Ykw(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9R in E,W.
unfold walk_cost;set(size:=Ykw(w2n p0)0(w2n len0)).
replace(17+(47+624*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+624*size))))))by(change(2+(2+(4+(2+(7+(47+624*size)))))=17+(47+624*size));lia).
eapply Ypt;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Ypt _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YBt _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=Ymj base(base+len)%w).
assert(off:Ymj base base=0)by(unfold Ymj;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Ytd,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaR in Work;cbn[work_layer]in Work.
set(loop:=While(fst Yo2) (snd Yo2))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaB YE loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+624*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,Ymj;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaR in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(47+624*size)) ||change(1+(q+2)<=7+(47+624*size));nia.
Qed.
End QdYw.
Module QdYx.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ QdX QhP.
Import Qmg Qxt QsI QqJ QbQ Qbf Qmv Qs1 QdIk QdIj.
Import IRBackCapDecoderItems(YkOG).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXr QdYw.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb4.Ybr F).
Definition validate_steps size:N:=144+624*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykw(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykw(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YE(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YE c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(Yeg(YaN Y8R)YaKk(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGr p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(Yeg(YaN Y8R)YaKk(YaKj(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(Yeg(YaN Y8R)YaKk _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YE in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykw(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply YhsU.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=624.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykw(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykw(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrK p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*Ykw(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDV _ ?h ?b,In:YrK _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlC7 p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDV _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YrK _,Fit:YDV _ ?h ?b|- _=>pose proof(YkO7 p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(Y2R(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykw(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykw(w2n p)0(w2n len) ->k<=count_steps(Ykw(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykw(w2n p)0(w2n o) /\a<=20+count_rate*Ykw(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrK(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykw(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykw(w2n p)0(w2n o)+1<=Ykw(w2n p)0(w2n o+w2n t) /\ Ykw(w2n p)0(w2n o)+Ykw(w2n(p+o)%w)0(w2n t)<=Ykw(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkO7 p o B);pose proof(YkOG p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkO6(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2R(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(Yhvs c(n2w 1))as S1;rewrite Y1W in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(YeY(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2R(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrK _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2R(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkOG p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkO6(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdYx.
Module QdYy.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg QbQ Qbf Qs1 QdIj QdXr QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCh:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfg room_cost).
Proof.
apply(YuX F _ _ _ _ _ alloc_lookup);pose proof YiCh as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWz 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfg room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yg9.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykw(w2n p)0(w2n len)) ->k<=count_steps Yg9.
Proof. pose proof(YkO5(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem item_price:@Yb7 F YE(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb7 F YE(Yh guestFn_rlp_list_count) (count_steps Yg9).
Proof.
refine(Ypu F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yg9 in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(YeY(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Yds F(YaN decode_table).
Proof.
apply set_price;[exact(YWz 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydp(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb7 F YE(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydp _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Yeg _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yg9,item_cost,decode_cost).
End QdYy.
Module QdYz.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg QbQ Qs1 QdIj QdXr QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=440.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCh:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfg room_cost).
Proof.
apply(YuX F _ _ _ _ _ alloc_lookup);pose proof YiCh as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWz 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfg room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yg9.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykw(w2n p)0(w2n len)) ->k<=count_steps Yg9.
Proof. pose proof(YkO5(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Theorem item_price:@Yb7 F YE(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps Yg9+540*Yg9.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps Yg9+540*w2n i.
Theorem slices_price:@Yb7 F YE(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=Ykw _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yg9)by(eapply N.le_trans;[exact Sz|apply YkO5;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(YeY(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdYz.
Module QdZ0.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5Y Qva Qa3J Qa5Z Qa5X Qbf Qar QT QN QQ Qap QfR Qa0X Qbt QJ QdIm.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpn QdXr QdYx QdIj Qs1.
Definition quick_read:=QdIm.capped_prices|+ (strlit "rlp_item",QdYz.item_cost) |+ (strlit "rlp_list_count",count_steps Yg9) |+ (strlit "rlp_list_to_slices",QdYz.slices_cost) |+ (strlit "rlp_decode_fully",QdYy.decode_cost).
Definition capped_prices:=List.fold_left YkOH YkOI quick_read.
Lemma capped_prices_sound F:@Yds F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkOK;unfold quick_read.
refine(Ylu _ _ _ _ _ _ _ _(QdYy.decode_price F)).
refine(Ylu _ _ _ _ _ _ _ _(QdYz.slices_price F)).
refine(Ylu _ _ _ _ _ _ _ _(QdYy.count_price F)).
refine(Ylu _ _ _ _ _ _(QdIm.capped_prices_sound F)_(QdYz.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Ydp(YaN capped_prices) (snd Yiy)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Ydp(YaN capped_prices) (snd Yiy)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat6(YaN capped_prices) (Y2m(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat6(YaN capped_prices) (Y2m(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y2m decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y19 F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb7 F YE(snd Yiy)decoder_row)by exact(Yeg _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y8A F(strlit "_decode_witness_node") (Y2m(decoder_from_row decoder_row))).
{ apply(Yat5 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat3 F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yafj _ _ _(capped_prices_sound F) (Yafr _ _ _(capped_prices_sound F)Node)Yafb _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbY root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZ0.
Module QdZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1D QgE Qa0X QfR Qbt Qap Qaz Qbf QbQ QcM.
Import QdIm QdZ0 QbZ.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeS with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeS)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd Yiy with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=21287455584669.
Lemma other_quote:Ydp(YaN capped_prices)other=Some other_price.
Proof. vm_cast_no_check(eq_refl(Some other_price)). Qed.
Print other_price.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeS w ->w<>n2w 1 ->mapped s ->evaluate(snd Yiy,s)=(None,t) ->source_work YE(snd Yiy)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yiy,s)=evaluate(other,s))by(apply Ym8;exact G).
rewrite A in E.
destruct(YaB YE other s)as[k K].
assert(B:@Yb7 F YE other other_price)by exact(Yeg _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YE(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))YaHc other)s=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaR in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdZ1.
Module QdZ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1D QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz Qbf QdKV QdKU QdKW QcM Qc6 QdZ1.
Import QdXk QdYu QdYv QdIm QdZ0 QdY2 QbZ.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeS w ->w<>n2w 1 ->mapped s ->evaluate(snd Yiy,s)=(res,t) ->res<>Some TimeOut ->source_work YE(snd Yiy)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yiy,s)=evaluate(other,s))by(apply Ym8;exact G).
rewrite A in E.
destruct(YaB YE other s)as[k K].
assert(B:@Yb7 F YE other other_price)by exact(Yeg _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YE(If(Cmp Equal(Var Local YeS)(panLang.Const(n2w 1)))YaHc other)s=Some j)in W.
rewrite YaR in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaR in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdXk QdYu QdYv.
Lemma scan_floor:floor_ok(snd Yiy)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb7 F YE(snd Yiy)price.
Hypothesis Fits:price<=87400000000000/\ 4800000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+48)/48.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Yvq s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YE witness_scan s=Some k ->k+owed C r t<=YE witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Yke7 C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(Yew _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YE witness_scan<=100000000000*due mode).
{ assert(S:YE witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Yvq z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+221)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHv _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YE witness_scan)by(vm_compute;reflexivity).
assert(Spend:bank d+(j+YE witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+48))48 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(due mode)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdZ2.
Module QdZ3.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qmg Qs1 QdIj QdXr QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdYz Qad QcJM.
Lemma slice_cap(p n e:word 64):w2n(Yab p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=Yg9 ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(Yhvt _ D)as[L U];unfold Yg9 in N.
unfold YOr,Ycp in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yab in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)YhxP);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(YhxQ F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfg,priced].
Definition slices_cost:N:=1000+count_steps Yg9+540*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yab arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps Yg9+540*w2n i.
Theorem slices_price:@Yb7 F YE(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypu F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold YhxP in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=Ykw _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yg9)by(eapply N.le_trans;[exact Sz|apply YkO5;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(YeY(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YRn;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End QdZ3.
Module QdZ4.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5Y Qva Qa3J Qa5Z Qa5X Qbf Qar QT QN QQ Qap QfR Qa0X Qbt QJ QdIm.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpn QdXr QdYx QdIj Qs1.
Definition quick_read:=QdIm.capped_prices|+ (strlit "rlp_item",QdYz.item_cost) |+ (strlit "rlp_list_count",count_steps Yg9) |+ (strlit "rlp_list_to_slices",QdZ3.slices_cost) |+ (strlit "rlp_decode_fully",QdYy.decode_cost).
Definition capped_prices:=List.fold_left YkOH YkOI quick_read.
Lemma capped_prices_sound F:@Yds F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkOK;unfold quick_read.
refine(Ylu _ _ _ _ _ _ _ _(QdYy.decode_price F)).
refine(Ylu _ _ _ _ _ _ _ _(QdZ3.slices_price F)).
refine(Ylu _ _ _ _ _ _ _ _(QdYy.count_price F)).
refine(Ylu _ _ _ _ _ _(QdIm.capped_prices_sound F)_(QdYz.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Ydp(YaN capped_prices) (snd Yiy)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Ydp(YaN capped_prices) (snd Yiy)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat6(YaN capped_prices) (Y2m(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat6(YaN capped_prices) (Y2m(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y2m decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y19 F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb7 F YE(snd Yiy)decoder_row)by exact(Yeg _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y8A F(strlit "_decode_witness_node") (Y2m(decoder_from_row decoder_row))).
{ apply(Yat5 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat3 F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yafj _ _ _(capped_prices_sound F) (Yafr _ _ _(capped_prices_sound F)Node)Yafb _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbY root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZ4.
Module QdZ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz Qbf QdKV QdKU QcM Qc6.
Import panProps.
Import QdXk QdYu QdYv QdZ2 QbZ.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yd8 C(set_var key v s)q n) ->Yd8 C s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed C o z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yd8 C s p a ->Yd8 C s(Seq p(panLang.Return e)) (1+(a+YE(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YE(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YE(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YE(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIm QdZ4.
Definition witness_rate:N:=4800000000000.
Definition body_allowance C:=YE witness_scan+23*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaI s hp fp sp ->YbA hp fp sp ->Yd8 C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb7 F YE(snd Yiy)decoder_row)by exact(Yeg _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=87400000000000/\ 4800000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yd8 C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yd8 C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yd8 _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysi;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybx(n2w 0) /\ Ya entry YeS(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Yvq s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[chain_work]in L;change(pending 1)with 875 in L;nia.
- exact(fun R=>proj2(Yew witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YE ?p] =>let x:=eval vm_compute in(YE p)in change(YE p)with x end;lia.
Qed.
End QdZ5.
Module QdZ6.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcE Qaw Qb7.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qci Qar QcM QdZ5 QcK QcL Qdk.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Ybv C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yli scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdZ6.
Module QdZ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR QbQ QcM.
Import panProps.
Import QbZ QfH QdIm QdZ5.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdZ6 QcK QcL QJ QG.
Definition YlEG:N:=Eval vm_compute in body_allowance witness_rate+100.
Definition from_base:N:=Eval vm_compute in(YlEG+6170446031349).
Definition decode_base:N:=(YlEG+6170446031243).
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",(YlEG+54));(strlit "_decode_witness_node_mpt",(YlEG+21)); (core_name,(YlEG+0))].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Ycq witness_rate QG.entry_call(set_clock k s0) (Ybp funded_prices)).
Proof.
refine(Ybk _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(YkVy witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydy;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YzH.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdZ7.
Module QdZ8.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcE Qaw Qb7.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qci Qar QcM QdZ5 QcK QcL Qdk.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdZ7 QAB QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yd8 C s mpt_in from_base).
Proof.
intro Big;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yli mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yew mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QdZ8.
Module QdZ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR Qbt Qap Qbf QbQ QcM Qc6.
Import panProps.
Import QbZ QdIm QdKb QdZ0.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some YkeL.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaN capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=YkeA) ->@Yb7 F YE p 150.
Proof.
intros D.
assert(Q:exists n,Ydp(YaN capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(Yeg _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb7 F YE leaf_body leaf_cost.
Proof.
refine(YBK _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply YkeM with(p:=nonce_step);[exact YkeJ|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply YkeM with(p:=YkeA);[exact YkeK|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QdZ9.
Module QdZA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Qaa Q9h.
Import Ast.
Import Parameters.
Import QbB QfR Qa1J Qbt Qap Qaz Qbf QbQ QcM.
Import panProps.
Import QbZ QdIm QdKb QdZ0.
Import Qdx QcV Qbt QdZ9.
  Section Upto.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition upto s p n:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=n.
Lemma YlEH s p n:@Yb7 F YE p n ->mapped s ->upto s p n.
Proof. intros B M r t k E Nt W;exact(B s r t k M E Nt W). Qed.
Lemma YlEI s key sh e q n:(forall v,eval s e=Some v ->upto(set_var key v s)q n) ->upto s(Dec key sh e q)(YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
destruct(bool_decide _);[|injection W as<-;lia].
rewrite<-?YaR in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaB YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J)as P.
change(YE(Dec key sh e q)+j<=YE(Dec key sh e q)+n);lia.
Qed.
Lemma YlEJ s p q a b:upto s p a ->(forall u,evaluate(p,s)=(None,u) ->upto u q b) ->upto s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J)as X;injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaB YE q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J)as X;pose proof(Q u eq_refl _ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
  Definition YlEK f:exp 64:=RField 2(Var Local(strlit f)).
Definition length_ok f cap s:=forall n,eval s(YlEK f)=Some(ValWord n) ->w2n n<=cap.
Definition YlEL f cap args:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w cap))(YlEK f))(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip.
Definition length_loop f p:prog 64:=While(Cmp asm.Lower(Var Local(strlit "i"))(YlEK f))p.
Lemma YlEM f cap s t:FLOOKUP(locals t)(strlit f)=FLOOKUP(locals s)(strlit f) ->length_ok f cap s ->length_ok f cap t.
Proof. intros Same Ok n E;apply Ok;unfold YlEK in*;cbn[eval]in*;rewrite Same in E;exact E. Qed.
Lemma YkXd f cap args s t:cap<dimword 64 ->mapped s ->evaluate(YlEL f cap args,s)=(None,t) ->t=s/\length_ok f cap s.
Proof.
intros Small M E;pose proof(Q1e.YID _ _ s t(proj1 M)E)as ->;split;[reflexivity|].
destruct(eval s(Cmp asm.Lower(panLang.Const(n2w cap))(YlEK f)))as[[[w]| |]|]eqn:G;try solve[unfold YlEL in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;discriminate E].
destruct(classical_dec(w=n2w 0))as[->|Ne];[|destruct(QamQ.Ydm5 _ args s s w(proj1 M)G Ne E)].
destruct(QHP.YeTQ s _ _ G)as(x&y&X&Y&Le).
cbn[eval]in X;injection X as<-;intros n N;rewrite N in Y;injection Y as<-.
rewrite w2n_n2w,N.mod_small in Le by exact Small;exact Le.
Qed.
Lemma YlEN f p cap s:nested_stride(strlit "i")p=Some 1 ->keeps_local(strlit f)p=true ->body_without_continue p=true -> @Yb7 F YE p 150 ->cap<dimword 64 ->mapped s ->Ya s(strlit "i")(n2w 0) ->length_ok f cap s ->upto s(length_loop f p)(YE(length_loop f p)+(YE(length_loop f p)+150)*cap).
Proof.
intros St Keep No Cost Small M I Ok r t k E Nt W.
refine(Yn7 YE _ p(fun u n=>mapped u/\length_ok f cap u/\exists i,Ya u(strlit "i")i/\w2n i<=cap/\n=cap-w2n i)150 _ _ _ _ _(conj M(conj Ok(ex_intro _(n2w 0)(conj I(conj(N.le_0_l _)(eq_sym(N.sub_0_r cap)))))))E Nt _ W).
intros z n v res u(Mz&Okz&i&Iz&Le& ->)G Nz _ B Good.
destruct(QxX.lower_true z _ _ v G Nz)as(x&y&X&Y&Lt).
pose proof(eq_trans(eq_sym X)Iz)as Xi;injection Xi as ->.
pose proof(Okz y Y)as Cap.
split;[intros j J;exact(Cost(dec_clock z)res u j Mz B Good J)|].
destruct res as[a|];[destruct a;try lia;exfalso;exact(YaHu _ No _ _ B)|].
pose proof(Yhx(strlit "i")p 1 St(dec_clock z)i Iz)as Next;rewrite B in Next.
pose proof(YeN(strlit f)(p,dec_clock z)Keep None u B(or_introl eq_refl))as Same.
assert(Up:w2n(i+n2w 1)%w=w2n i+1)by(rewrite Yo by lia;reflexivity).
exists(cap-w2n(i+n2w 1)%w);split;[lia|split;[exact(YI _ _ _ _ B Mz)|split;[exact(YlEM f cap(dec_clock z)u Same Okz)|]]].
exists(i+n2w 1)%w;split;[exact Next|split;[lia|reflexivity]].
Qed.
End Upto.
  Definition starts f(p:prog 64):bool:=match p with Seq(If(Cmp asm.Lower _(RField _(Var Local v)))_ _)_=>bool_decide(v=strlit f)|_=>false end.
Definition YlEO a b(p:prog 64):option N:=if starts "f0" p then a else if starts "f1" p then b else None.
Definition part f:prog 64:=match QmF.marked_regions(fun p=>if starts f p then Some 0 else None)leaf_body with(p,_)::_=>p|_=>panLang.Skip end.
Definition YlEP(p:prog 64):prog 64:=match p with Seq _ q|Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition nonce_rest:=Eval vm_compute in YlEP(YlEP(YlEP(YlEP(part "f0")))).
Definition balance_rest:=Eval vm_compute in YlEP(YlEP(YlEP(YlEP(part "f1")))).
Definition YlEQ:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[Var Local(strlit "acct_out");panLang.Const(n2w 8)];panLang.Const(n2w 32)].
Definition restart:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Example Y8v:part "f0"=Seq(YlEL "f0" 8[panLang.Const(n2w 21)])(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))).
Proof. vm_compute;reflexivity. Qed.
Example balance_shape:part "f1"=Seq(YlEL "f1" 32[panLang.Const(n2w 22)])(Seq YlEQ(Seq restart(Seq(length_loop "f1" YkeA)balance_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition quote:=Ydp(YaN capped_prices).
Definition worth o:N:=match o with Some n=>n|None=>0 end.
Definition plain p:N:=worth(quote p).
Definition YlER f p cap:=YE(length_loop f p)+(YE(length_loop f p)+150)*cap.
Definition YlES:N:=Eval vm_compute in 1+(plain(YlEL "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlEQ+(1+(plain restart+(1+(YlER "f1" YkeA 32+plain balance_rest))))))).
Definition no_loops(_:exp 64)(_:prog 64):option N:=None.
Definition nonce_tail:N:=Eval vm_compute in worth(QmF.region_quote(YlEO None(Some YlES))no_loops(YaN capped_prices)nonce_rest).
Definition YlET:N:=Eval vm_compute in 1+(plain(YlEL "f0" 8[panLang.Const(n2w 21)])+(YE(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YE(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlER "f0" nonce_step 8+nonce_tail))))).
Definition YlEU:N:=Eval vm_compute in worth(QmF.region_quote(YlEO(Some YlET)None)no_loops(YaN capped_prices)leaf_body).
Print YlEU.
Lemma quoted {F}p n:quote p=Some n ->@Yb7 F YE p n.
Proof. exact(Yeg _(capped_prices_sound F)p n). Qed.
Lemma YlEV:YlES=1+(plain(YlEL "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlEQ+(1+(plain restart+(1+(YlER "f1" YkeA 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl YlES). Qed.
Lemma YlEW:YlET=1+(plain(YlEL "f0" 8[panLang.Const(n2w 21)])+(YE(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YE(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlER "f0" nonce_step 8+nonce_tail))))).
Proof. vm_cast_no_check(eq_refl YlET). Qed.
Lemma YNS p:quote p<>None ->quote p=Some(plain p).
Proof. unfold plain;destruct(quote p);[reflexivity|contradiction]. Qed.
Local Opaque quote plain.
Theorem YlEX {F}:@Yb7 F YE(part "f1")YlES.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite YlEV;fold(upto s(Seq(YlEL "f1" 32[panLang.Const(n2w 22)])(Seq YlEQ(Seq restart(Seq(length_loop "f1" YkeA)balance_rest))))(1+(plain(YlEL "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlEQ+(1+(plain restart+(1+(YlER "f1" YkeA 32+plain balance_rest))))))))).
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact M]|intros u E;destruct(YkXd "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact M]|intros u Z].
pose proof(YI _ _ _ _ Z M)as Mu.
pose proof(YlEM "f1" 32 s u(YeN(strlit "f1")(YlEQ,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcZ _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply YlEJ.
- refine(YlEN "f1" YkeA 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlEM "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact(YI _ _ _ _ L Mu)].
Qed.
Definition always {F}(_:prog 64)(_:state 64 F):Prop:=True.
Lemma YlEY {F}a b p n:(forall q m,List.In(q,m)(QmF.marked_regions(YlEO a b)p) ->@Yb7 F YE q m) -> @QJ.context_checks F always(fun _=>true)no_loops p ->QmF.region_quote(YlEO a b)no_loops(YaN capped_prices)p=Some n ->@Yb7 F YE p n.
Proof.
intros Parts Checks Q s r t k M E Nt W.
refine(QmF.Y2t(YlEO a b)no_loops(YaN capped_prices)always(fun _=>true)(fun _ _ _ _ _ _ _ _=>Logic.I)_ p n _ Checks Q s r t k Logic.I M E Nt W).
- intros f ps q sh m D L z ? ? ? _ Mz;exact(capped_prices_sound F f ps q sh m D L z _ _ _ Mz).
- apply QmF.YRW;intros q m In z ? ? ? _ Mz;exact(Parts q m In z _ _ _ Mz).
Qed.
Lemma YlEZ {F}:@Yb7 F YE nonce_rest nonce_tail.
Proof.
refine(YlEY None(Some YlES)nonce_rest nonce_tail _ _ _).
- assert(R:QmF.marked_regions(YlEO None(Some YlES))nonce_rest=[(part "f1",YlES)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact YlEX.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem nonce_part {F}:@Yb7 F YE(part "f0")YlET.
Proof.
intros s r t k M;revert r t k;rewrite Y8v.
rewrite YlEW;refine(_:upto s _ _).
apply YlEJ;[apply YlEH;[apply quoted,YNS;vm_compute;discriminate|exact M]|intros u E;destruct(YkXd "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlEI;intros v V;cbn[eval]in V;injection V as<-.
apply YlEI;intros v V;cbn[eval]in V;injection V as<-.
apply YlEJ.
- refine(YlEN "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlEM "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlEH;[exact YlEZ|exact(YI _ _ _ _ L M)].
Qed.
Theorem YlEa {F}:@Yb7 F YE leaf_body YlEU.
Proof.
refine(YlEY(Some YlET)None leaf_body YlEU _ _ _).
- assert(R:QmF.marked_regions(YlEO(Some YlET)None)leaf_body=[(part "f0",YlET)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact nonce_part.
- unfold leaf_body;cbn;repeat split;try(intros extra Bad;discriminate Bad).
- vm_compute;reflexivity.
Qed.
End QdZA.
Module QdZB.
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
Import QcL Qgf Qdk Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QJ QdZ9 QdZA.
  Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QdZ9 QBd Qdk QfO Qx0.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlEb:=(strlit "ws_account_leaf",QdYQ.leaf_steps)::root_layers.
Lemma YlEc:Y3n YlEb.
Proof.
assert(D:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
refine(YRu _ _ _ _ _ _ root_layers_covered D _).
refine(Ybk _ _ _ Ycw);intros input ctxt s0 k _;apply Ydy;apply QdYQ.Y5W.
Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",YlEU)::YlEb.
Definition price_of m p:=match YmB(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:Y3n refreshed.
Proof.
apply Ykbh;[|vm_compute;reflexivity].
refine(YRu _ _ _ _ _ _ YlEc account_decl _).
refine(Ybk _ _ _ Ycw);intros input ctxt s0 k _;apply Ydy;exact YlEa.
Qed.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y3n cached.
Proof.
refine(Ykbh refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Print cache_cost.
Print optional_cost.
Print root_cost.
End QdZB.
Module QdZC.
Import QnU Qaet.
Import QahB QafX Qafb.
Import QafD QgV QmJ QafE QafW.
Import Qaeu SiteTracker QT Qab QQ Qaw Qah.
Import QcK Qy8 QcL Qqm Qbq QaX Qf2 Qa4 QaR Qcu QG QN Qao QaH QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QahB QDa.
Import Qaql QafE Qex QfF Qa3 QaH.
Import QT QN QQ Qah Qaw Qar Qa4 QaMt QJ QG QgV QmJ.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QEl.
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
Import QT QN Qbb Qar QQ.
Import alist.
Import QJ Qgb QiN QQ Qaz Qnj QbZ Qa6Q QlK QG QcK QcL Qgf QdK4 QdK9 QnU Qfb Qaw Qah.
Import panSem.
Import QN QQ QT QlK QJ QiN Qa7e QG QaM.
Import Qaer QnU Qa8P QrC Qar.
Import panProps.
Import Qao Qbb QlK Qje Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qar Qx0 QdK9 Qa8P Qaet Qaer Qaeu QrC Qa6Q QfR.
Import Qll QmF QdYg QdYd.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdOk QG.entry_call start/\YbIa QG.entry_call start/\YbGG QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLN)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs2 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydx5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQ8(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7Q start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQs input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQ5 start M B Sites)as Fill;pose proof(YdOl QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdOj start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YDU with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YDU=Seq(While Yix YhA)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YDU,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ybk _ _ _(Yad _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YDU tail_price).
{ intros s R M;destruct(YdOS start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb25 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdZC.
Module QdZD.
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
Import QN QT QQ QaP Qad QJ QG QaT QkC QbY Qci Qar QaEx Qh5 Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qll QdYI Qad Qev.
Definition cap_mark(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Theorem cap_arenas {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YGB u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yli cap_mark start u YGB lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma cap_space {F}(s:state 64 F):YZ s ->QdYI.room s<=251658241+depth.
Proof.
intros(hp&fp&sp& (Ph&_) &Low&High&_).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold QdYI.room,lift,Yo8;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End QdZD.
Module QdZE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN.
Open Scope N_scope.
Import Qb4.
Import Ast.
Import Qva.
Local Opaque Yi.
Import QJ QdYI.
Lemma YlEd C available {F} p q(s:state 64 F)a b:room s<=available ->pays C s p a -> (forall u,evaluate(p,s)=(None,u) ->Ybr u q(b+C*room u)) ->Ybr s(Seq p q) (1+((a+C*available)+b)).
Proof.
intros Init left right r t k E good W;pose proof(N.mul_le_mono_l _ _ C Init)as Room;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaR in W;destruct(YaB YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+((a+C*available)+b));lia.
- destruct(YaB YE q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J)as Cost;cbn[QdYI.left]in Cost;pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+((a+C*available)+b));lia.
Qed.
End QdZE.
Module QdZF.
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
Import QU QT Qb4 QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo QiD QxN Qb4 Qll QJ Qe7 Qhz QaR Qpu QdYI QdZE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdYn.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=YVi(count_word "sw") (YVi zero(1+((scan_cost(below(strlit "i") (var "cap"))Ytf r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYZ root start L.
Hypothesis Env:YhX root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YGB s ->room s<=available.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start Ytf r1 ->YbY root start YCi r3 ->YbY root start account_row r4 ->YbY root start YPG e ->YbY root start YGB(heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybr s YGB(heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSB root start);[exact R|];intros v V R1.
pose proof(YKc _ _ _ _ _ Tab Slot V)as ->.
apply(YSB root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YMq;[discriminate|apply YAF]).
rewrite E2 in R2|-*.
apply(YlEd C available);[exact Initial| |].
{ refine(counted_pays C root start s2(strlit "i")(var "cap")Ytf pos r1 L _ small _ _ _ Row1 _ M(YAF _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YXJ "cap" Ytf pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkLR(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
match goal with|- Ybr _ _(?d+(w+?h)+C*room s3) =>replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YkLS;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(pays_work C _ _ _(Wit _ Rb M3)a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YMq;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2j;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YCi YkLX pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(YXJ "cap" YCi pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YAF|apply YMq;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSB root start);[exact R6|];intros av AV R7.
pose proof(YKc _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2j;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YPG apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(YXJ "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YAF|apply YMq;[discriminate|apply YAF]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End QdZF.
Module QdZG.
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
Import QT Qap QQ QN QbZ.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo Qll QJ Qe7 Qap Qhz QaR QmF Qpu QdYI QdYn QcM QdZ8 QdZ7 QAB QDw QdYq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYr QdZF.
Definition fee b:=YE funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYZ root start L.
Hypothesis Env:YhX root start callee.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(Yxs _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Definition low_root_calc available L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLb) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)Ytf) (fun r1=>bind(region_quote no_marks no_loops callee YCi) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YPG) (fun e=>region_quote(mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYZ root start L.
Hypothesis Env:YhX root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YGB s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee from_base=Some n ->YbY root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YM0 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YVU(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start Ytf r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C from_base available small Counts Fund Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YM0 root start _ _ replay n Env _ Q);apply YRW;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdZG.
Module QdZH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG.
Import words.
Import QG Qai1 Qa7 Qag QQ QJ QN QT QU Qbs QaH Qai QY Qgy QaX Qae Qad Qac Qah QaT QaL Qaw QZ Qhf QaJ QbY Qb8 Qab Qau Qfw QaE Qd4 Qa8 QbL QsJ Qfv QfG Qao.
Import QbJ Qem.
Import option.
Import QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import Qb7 QcE.
Import QfR Qgn Qgb QBa QvO.
Import QTP QaYG Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 QnD Qh7.
Import QaJ QNp QLe Qas QZ QQw QaE Qau Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import QaJ QNp Qb0x QZ QaL QQ QaH QfG Qac QJ Qab Qfv QY QN Qae Qbs.
Import Base.
Import Qaw Qas QZ QaM QfG Qfv Qau Qad QU Qbs QhS QcYL QcYM QT Qah QbJ QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq Q8M Qas Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Q0B Qok QaK QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QaE.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV Qg6 Qpg QdP Qb7.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import QcE Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa QbJ Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG Qb8 QaH QT QU Qao QN QQ QaL QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI Qwf.
Import Qad Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 Qb7 QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QtH QFg QTK.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import QaK Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qai Qoz QTO QcE Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qd4 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e Qbis QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qiv QaT QdP Qko Qdu QpN QRU Qzt QaE Qas QaL Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaH QJ Qa4 QaR Qab QU.
Import Qao FrameIterationWork.
Import QY Qex Qag Qcu QjJ QcB Qbs Qae Qad QbJ Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ QyI Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy Qhf QbY Qb8 Qd4 Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV QM4 Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 QnD Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0 Qwo.
Import Qkm.
Import Qv8 QDD QL7 QaE QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau Qa7 QDN QaL.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel QHc.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QtH QRo Qh8 QaK.
Import Qeg.
Import QcE Qb7 Qaw.
Import Q7S Qae QbRZ Qac Qah Qag QU.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW QbJ Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qad Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG QkT.
Import Qag QiS Qjf Qn3 QmG Qol QbJ QbM Qm3 Qjz Qnr Qnw QpO QgU QaJ QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qkj QZ Qab Qac Qgk Qfs Ql8 Qae Qgx Qa3 Qpe Qbq QaR QjW Qa7 Qah Qaw QQ Qai Qhn.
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
Import QgV QsT QdP Qb7 Qg6 QgU Qpy QmJ QSN.
Import Qcnu Qcnv Qsp Qcnx Qcny.
Import FrameIterationWork Qa4 QaR QqQ QhQ QoF Qrb QjB.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qse QoM QlH QoJ.
Import BBCopy.
Import QoV Qq3 Qou Qhn Qbq QaK QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB Q6j Q8f.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6g QUT.
Import Qcpi QsN Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal Qgy QaX Qhf Qb8 Qfw Qd4 Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 QnD Qh7.
Import Qah Qaw.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 Qac QaJ QdB Qab QaP QT Qag QU QQ QJ QN QEL Qau QaL Qit QaE QZ Qas QG QY Qae Qai QaT QHG Qa7 Qad QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH.
Import QrT Q9k Q6Q Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QaE QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ QbY QZ Qae Qad Qiz.
Import Q0S Qcq2 Qa7 QaX.
Import QaZQ QaY3.
Import QQG.
Import Qgy.
Import QZ Qa8.
Import QcF QaP QU Qah QEL QY Qc7 QkC Qpg QdB Qq7 QJ QaJ Qab QQ QG QN QT Qac Qad QaT QaK QcvB QcvD QctM QF0 Q6Q Q2P Qau Qae QdDs Qc3V Q6j QqP QaE QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qb8 Qfy ProtectedGlobal.
Import SiteTracker Q9z QrT QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz Qai Qaw QdP QaM Qsw Qanm Qanx Qanp Qann Qano Qans Qg6 Qanr QaL QdDr QdDv QdDw QdE0 QdE1 QdDu Qag QdEO QdEk QdEi QdFg.
Import QdFk QdIL Qll QdIM QTU QdBi Qaqh Qpg Qau QaK QHG QanR Qaon Qaqb Qanr QaoR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition table_limit:=4194301.
Example table_limit_checked:YCw 20=table_limit.
Proof. vm_compute;reflexivity. Qed.
Lemma capacity_mono stride:20<=stride ->YCw stride<=table_limit.
Proof.
intros W;rewrite<-table_limit_checked;unfold YCw.
apply N.sub_le_mono_r,N.div_le_compat_l;lia.
Qed.
  Import Qwo Qd4.
Definition YlEe:N:=2097150.
Lemma instance_limit {F}(s:state 64 F)hp r:mapped s ->Ybi s hp r ->exists pos,Yao s(Yq r)24 pos/\w2n pos<=YlEe.
Proof.
intros M R.
destruct R as(_&Key&_&_&_&_&_&_&pos&next&live&slots&Lay&_&_&Bal&Bound&_).
pose proof(YauH _ _ _ _ _ _ _ _ _ M Lay)as(Cap&_).
pose proof(proj1(proj2(proj2(proj2(proj2 Lay)))))as Wide.
assert(W:20<=table_stride r).
{ unfold Ylj in Key;lia. }
pose proof(capacity_mono(table_stride r)W)as Width.
exists pos;split;[apply Lay|].
unfold Yuk in Bal;unfold YlEe,table_limit in*.
destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z|];lia.
Qed.
Lemma instance_room {F}(s:state 64 F)hp r:Ybi s hp r ->w2n(Yq r)+88<=w2n hp.
Proof. intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);unfold Yc5 in*;lia. Qed.
Section Replay.
Context {F:Type}.
  Theorem replay_is_quiet(start en:state 64 F)cache upper bs storage ws lo hi:mapped start ->base_addr start=n2w 2701131776 ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ya en(strlit "out")upper ->YPV en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y5g start en upper ws lo hi bs storage ->YkM5 en upper hi.
Proof.
intros M B Constants P Pw Sites En H Al Cap External Placed Gap(_&Low&Sp&Hi&Older&Ws&Layout&Bs&BsFit& (top&row&Hp&Slot&Row&Size) &Sw&Ready&Width&Floor).
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
intros q caller D E Path.
destruct(Ydws start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P Pw En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path)as(r&_&_&Q).
exact Q.
Qed.
End Replay.
Example YOz:keeps_key(strlit "bs")Ydx list_site=true/\keeps_key(strlit "ws")Ydx YaO=true/\ keeps_key(strlit "bs")Ydx YaO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem root_counts_at_entry input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjyS start(1+1) ->Yg7 start -> (forall b,reached QG.entry_call start YaO b ->YlF YaO b(Yjf start)Y6b) ->forall en,reached QG.entry_call start replay en ->1<=clock en ->YYZ replay en YlEe.
Proof.
intros D start Arch Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(Yf6 start M Base(Yf7 _(proj1 M)Pairs))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Men.
  destruct(Ydrn start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Ydrj e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaO b site caller)by exact(ProofBatch0064.Qaml.lreach_compose _ _ _ _ _ _(YAH _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(YtP list_mark(strlit "compute_state_root")YaO list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YAH _ _ _ _ _ PathY)as Lb.
pose proof(reached_trans _ _ _ _ _ _ Rb(Yaa _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(Yay _ _ _ _(Yaa _ _ _ _ Ly));lia).
  destruct(Ydx1 input ctxt s0 k en D Re U P Frames)as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9& (hc&row&Hc&Slot72&Row&Size) &Sw&Ready&Width&Floor).
assert(hc=cache)by(unfold Yn in Hc,H;rewrite Hc in H;injection H as X;exact X);subst hc.
destruct location_keys_checked as(_&_&CBs&_).
assert(BsY:FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-Bs,Een;change(FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals caller)(strlit "bs"));symmetry.
exact(proj2(Yai _ _ CBs _ _ _ _(proj1 My)(proj1 YOz)(Yaa _ _ _ _ Ly))). }
  assert(WsBs:w2n ws+8<=w2n bs).
{ destruct(Yk4M input ctxt s0 k b sys 0 D U P Rb Rs ltac:(lia))as(w0&b0&lo0&hi0&Ws0&Bs0&Room&_).
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yai _ _ QdFg.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YOz))(Yaa _ _ _ _ L))). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yai _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YOz))(Yaa _ _ _ _ L))). }
rewrite Ws,Ws0 in E1;injection E1 as ->;rewrite Bs,Bs0 in E2;injection E2 as ->;lia. }
  destruct(YtP Ydrh(strlit "compute_state_root")list_site Ydri y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(reached_trans _ _ _ _ _ _ Ry(Yaa _ _ _ _(YAH _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
assert(Entered:exists ll lt,QJ.entry_call y(strlit "build_block_access_list_rlp")[]listbody ll lt).
{ destruct YkBA as(kk&sh&q&Es&_).
destruct(QdDY.lreach_first _ _ _ _ Ly)as[(E&_)|(r&u&Step&_)].
- rewrite E,Es in Here;destruct Here as(Bad&_);discriminate Bad.
- rewrite Es in Step;inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 _ _ _];subst.
exists ll,lt.
pose proof(QdEk.YXb y _[]bd ll lt listbody My Enter1 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
exact Enter1. }
destruct Entered as(ll&lt&Eq0).
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry YkBB Eq0)as Rl.
destruct(Arch y[]ll lt bs Rl Eq0 Ty BsY)as(bo&arr&pl&rows&n&cell&Cat&Room&Reads).
pose proof Cat as(_& (idx&hj&key&log&owner&tab&Hj&_&Jy&_&_&_&LogBo&BoArr&_) &_).
set(low:=n2w(w2n log+YP):word 64).
assert(Lw:w2n low=w2n log+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(YjyQ y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as Band.
destruct(YkM0 y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as(hp&st&ac&Hy&Ty0&Rst&Rac).
set(J:=spared y bs low arr)in*.
set(P0:=fun s:S=>YkLw s hp bs st ac J).
assert(Frame:forall s t:S,Yj t=Yj s ->P0 s ->P0 t)by(intros s t E;exact(YkLy s t hp bs st ac J E)).
assert(Calls:YlF list_site y P0 YkB9).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkB9 in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkBC y q u xs Lq Hq)as(-> & -> & ->).
assert(Own1:P0 y)by exact(Frame(Yj y)y eq_refl Own).
apply(Frame z(Yj z)eq_refl).
pose proof(QdEk.YXb y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl1.
exact(YkM3 start y z ls1 r bo arr pl rows n bs cell low hp st ac M Base Rl1 Body Cat Band Hy Rst Rac Own1).
- exact(Ydrc list_site y P0 _ q u _ xs body ls1 rt1(proj1 My) (Ydrz list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yj before)before eq_refl).
refine(Ydre list_site y P0(fun _=>false)Ydrh YkB9 _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yj y)eq_refl Ty0). }
rewrite Phrase in End.
destruct(Ydrm before caller site args replay ls rt Mbefore End Here Enter)as(upper0&Hp&_&Out0&Heap&Mem&Dom&Byte&Glob&Grow&Cap).
rewrite<-Een in Out0,Heap,Mem,Dom,Byte,Glob.
unfold Ya in Out0,Out;rewrite Out in Out0;injection Out0 as<-.
pose proof Before as((h1&Hh1&Lh1&Lim1) &_).
assert(h1=upper)by(unfold Yn in Hp;rewrite Hh1 in Hp;injection Hp as X;exact X);subst h1.
assert(NotHeap:strlit "bs"<>strlit "heap_ptr")by discriminate.
assert(Ten:YkLw en hp bs st ac J).
{ refine(YkLx before en hp bs st ac J J Dom Byte _(Glob(strlit "bs")NotHeap)_ _ _ _ Before).
- exists(Yab upper(n2w 32));split;[exact Heap|specialize(Grow Lim1);lia].
- intros;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros x Jx;split;[intros ? ? ? _ _;now rewrite Mem|exact Jx]. }
destruct Ten as(_&_&Bs88&Ss&Sa&Os&Oa&Rds&Rda&Values).
assert(Same:Yq st=Yq storage).
{ destruct Ss as(_&A),Sw as(_&B0);unfold Yl in A,B0;rewrite A in B0;injection B0 as X;exact X. }
rewrite Same in Values.
assert(Counted:forall r,w2n bs+80<=w2n(Yq r) ->Ybi en hp r ->YkM4 en upper hi YlEe(Yq r)).
{ intros r Above Rr;split;[lia|split;[pose proof(instance_room en hp r Rr);lia|exact(instance_limit en hp r Men Rr)]]. }
refine(YkMH en cache upper hi row storage bs(Yq ac)YlEe Men H Al Lim(proj1 Row)Bs Slot72 F9 ltac:(lia)Sw Ready Sa(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YYt input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout)Floor _ _ _).
- rewrite<-Same;exact(Counted st Os Rds).
- exact(Counted ac Oa Rda).
- refine(YkLt en _ _ _ _ Values);intros v(x& <- &Above&Rx&_);exact(Counted x Above Rx).
Qed.
End QdZH.
Module QdZI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QN.
Import Ast.
Import QT Qdc Qa3D.
Import list.
Import Qa6H QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QU Qb4 QQ QJ Qap Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QxN Qh0 Qbf QdIp QbZ Qaz.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdIq.
Theorem YlEf {F} bound(s:state 64 F)al bl:mapped s ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->w2n al<=bound ->Qb4.Ybr s(Yh guestFn_common_prefix_length) (YkPF bound).
Proof.
intros M Al Bl Small;rewrite YkPE.
assert(Bound:Qb4.Ybr s(DecCall(strlit "n")One(strlit "min") [Var Local(strlit "al");Var Local(strlit "bl")] (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While Yb1H Yb1I) (panLang.Return(Var Local(strlit "n")))))) (YE(Yh guestFn_common_prefix_length)
+(9+((1+operand_steps(panLang.Const(n2w 0:word 64)))+(1+((4+(4+prefix_round)*bound)+(1+operand_steps(Var Local(strlit "n"):exp 64)))))))).
{ apply(YkPC(strlit "n")One(strlit "min")_ _ _ _ s[ValWord al;ValWord bl]);[cbn[extra.OPT_MMAP eval];rewrite Al,Bl;reflexivity|].
intros p ls rt Look;unfold lookup_code in Look;rewrite(proj1 M),Yb1M in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split.
- intros r t k E NT W;exact(Yeg(F:=F)(fun _=>None)ltac:(intros f ps p sh n _ Q;discriminate Q)_ _ YkPD _ r t k(M:mapped(set_locals _(dec_clock s)))E NT W).
- intros v u Run;lazymatch type of Run with evaluate(_,?en)=_=>assert(En:Ya en(strlit "a")al/\Ya en(strlit "b")bl)by(split;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)end.
pose proof(eq_trans(eq_sym Run)(Yadt _ al bl(proj1 En)(proj2 En)))as Same;injection Same as -> ->.
apply YaPe;intros z[= <-]_.
apply YxV.
+apply(prefix_scan_work bound _(YTw true al bl)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*unfold YTw;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
+intros w _ r t k _ _ W;rewrite YaR in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. }
intros r t k E NT W;refine(N.le_trans _ _ _(Bound r t k E NT W)_);unfold YkPF.
assert(A1:YE(Yh guestFn_common_prefix_length)<=10)by(vm_compute;discriminate).
assert(A2:operand_steps(panLang.Const(n2w 0:word 64))<=3)by(vm_compute;discriminate).
assert(A3:operand_steps(Var Local(strlit "n"):exp 64)<=3)by(vm_compute;discriminate).
set(x:=(4+prefix_round)*bound);lia.
Qed.
End QdZI.
Module QdZJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QmT QQ QJ Qap Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ QbQ Qbf.
Local Opaque source_work.
Section Charge.
Context {F:Type}.
Definition bill(s:state 64 F)p:=match source_work YE p s with Some n=>n|None=>0 end.
Lemma billed s p:source_work YE p s=Some(bill s p).
Proof. unfold bill;destruct(YaB YE p s)as[k ->];reflexivity. Qed.
Lemma YlEg s a b t:evaluate(a,s)=(None,t)->bill s(Seq a b)=1+(bill s a+bill t b).
Proof.
intro E;pose proof(billed s(Seq a b))as W;rewrite YaR in W;cbn[work_layer]in W;rewrite E,<-!YaR,(billed s a),(billed t b)in W;now injection W.
Qed.
Lemma YlEh s x sh e p v:eval s e=Some v ->bill s(Dec x sh e p)<=YE(Dec x sh e p)+bill(set_var x v s)p.
Proof.
intro E;pose proof(billed s(Dec x sh e p))as W;rewrite YaR in W;cbn[work_layer]in W;rewrite E,<-YaR,billed in W.
unfold set_var,set_locals in*;destruct(bool_decide _)in W;injection W as<-;lia.
Qed.
Lemma YlEi s e a b w:eval s e=Some(ValWord w) ->bill s(If e a b)=YE(If e a b)+bill s(if negb(bool_decide(w=n2w 0))then a else b).
Proof.
intro E;pose proof(billed s(If e a b))as W;rewrite YaR in W;cbn[work_layer]in W;rewrite E in W.
cbn[ValWord]in W;destruct(negb(bool_decide(w=n2w 0)))in W|-*;rewrite<-YaR,billed in W;injection W as<-;reflexivity.
Qed.
Lemma YlEj s k sh f args q vs pc ls rt v z:extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->bill s(DecCall k sh f args q)<=YE(DecCall k sh f args q)+ (bill(set_locals ls(dec_clock s))pc+bill(set_var k v(set_locals(locals s)z))q).
Proof.
intros A L R;pose proof(billed s(DecCall k sh f args q))as W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W;rewrite A,L in W.
destruct(clock s=?0)in W;[injection W as<-;lia|].
rewrite R,!billed in W;destruct(andb _ _)in W;injection W as<-;lia.
Qed.
Lemma YlEk(root:prog 64)(start:state 64 F):forall p,reached_loops root start(fun _ _=>None)p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma YlEl s p t n:mapped s ->evaluate(p,s)=(None,t) ->normal_quote_using(fun _ _=>None)(YaN Yb0v)p=Some n ->bill s p<=n.
Proof.
intros M E Q;refine(YVZ p s(fun _ _=>None)_(Yb11 p s)p n _ Q s None t _(reached_root _ _)M E ltac:(discriminate)(billed _ _)).
apply YlEk.
Qed.
End Charge.
End QdZJ.
Module QdZK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaB QJ QU QnL QN.
Import Ast.
Import QT Qa3D.
Import list.
Import Qa6I QgE Qa6J QaR Qbe Qa6K Qtj QQ Qa6O Qaz.
Import finite_map.
Import QN QT Qa6K QU QQ QJ QgE Qa6J QaB QnL Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ QdZI QdK1.
Local Opaque source_work.
Import QdZJ.
Lemma YlEm {F}(s u:state 64 F)pc ls rt val seg key level klen:mapped s ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")(n2w 0) ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->QJ.entry_call s(strlit "common_prefix_length")Yb1O pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->bill(set_locals ls(dec_clock s))pc<=40.
Proof.
intros M Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb1O in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord(n2w 0);ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YlEf 0 en(n2w 0)(klen-level)%w M _ _(N.le_refl _)_ _ _ Run ltac:(discriminate)(billed _ _)).
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YlEn {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yb1R,s)=(None,t) ->Y8E t \/(empty_step s t/\ bill s Yb1R<=118).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
destruct(classical_dec(Yb1s s))as[Pos|Zero];[left;exact(Yb1v s t Code Pos E(or_introl Off))|].
destruct(YdW _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1t s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdW _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;pose proof(Yxc a node 40 sl y Na Len Read2)as Vy;subst y.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as<-;rewrite Len in M';injection M' as<-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite<-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in*.
pose proof(YH1 _ _ _ _ _ b v Call)as Clock.
destruct(Yhp _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaT.
destruct(Yb1u b vs seg _ S L Args)as(key&lv&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb1O pc ls rt).
{ exists vs;auto. }
destruct(Yb1P b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w& -> &Small&_).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite<-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level/\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current&Nd).
pose proof(Yb1X after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(Yri _ _ _ _ Guard)in Tail.
destruct(Ykac after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;split.
2:{ pose proof(YlEm b z pc ls rt _ seg key lv klen M S L K Lv Kl Site Run)as Price.
eapply N.le_trans;[eapply YlEh;exact Read|].
apply N.le_trans with(6+112);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact Read2|].
apply N.le_trans with(6+106);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEj;[exact Args|exact Look|exact Run]|].
eapply N.le_trans with(25+(40+41));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[exact Price|]]|exact(N.le_refl _)].
rewrite(YlEi _ _ _ _ _ Guard).
eapply N.le_trans with(10+31);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
assert(Ma:mapped after)by exact(YI _(set_locals ls(dec_clock b))_ _ Run M).
eapply N.le_trans;[eapply YlEl;[exact Ma|exact Tail|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply Ycy;[discriminate|]);assumption.
Qed.
End QdZK.
Module QdZL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaO QaB QJ QgB QU QnL QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F QgE QaR Qa6K Qa6L QQ Qaz.
Import finite_map.
Import QN QT Qa6K QU QQ QJ QgB Qa6F QaO QgE QaB QnL QGo Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ QdK1.
Local Opaque source_work.
Import QdZJ QdZK.
Theorem YlEo {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yrb,s)=(None,t) ->Y8E t \/(empty_step s t/\ bill s Yrb<=208).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybf(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
destruct(YcCW s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yri _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ym8 _ _ _ _ Guard)in E;destruct(YdW _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqr _ _ _ _ Run)as(u&Check&Tail).
pose proof(YID _ _ entry u Code Check)as ->;destruct(Yqr _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YbiY entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y8E fin \/(empty_step z fin/\ bill z actions<=134)).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(YlEn z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
unfold actions;rewrite(YlEi _ _ _ _ _ G1),B1,(YlEi _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1h z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns)Price]].
+left;exact(Yb1d(strlit "k")s fin eq_refl P).
+right;split.
2:{ let p:=eval hnf in Yrb in change(bill s p<=208).
rewrite(YlEi _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YlEg _ _ _ _ Check),(YlEg _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YlEl;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YlEl;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply Ycy;[discriminate|assumption])]].
Qed.
End QdZL.
Module QdZM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QaB QJ QgB QXv QU QnL QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qa6G QgE QaR Qbe Qa6K QQ Qa6M Qaz.
Import finite_map.
Import QN QT QmT Qa6K QU QQ QJ QgB Qa6G Qa6F QaO QgE QaFe QXv QaB QnL Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ.
Local Opaque source_work.
Import QdZJ QdZL.
Theorem YlEp {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydz,s)=(None,t) ->~inactive(strlit "go")t -> (Yre t "level"<Yre s "level" \/ (bill s Ydz<=268/\ exists node,Ya s(strlit "node")node/\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdW _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdW _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdW _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqr _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Yqr _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcZ _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcU s(YcU(set_var(strlit "r")x1 s)(YcU(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcU(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb17 by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaT).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(YlEo mid z level M Lm Om Choose)as Step.
change(evaluate(YUi,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Yqr _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns)Price]].
+destruct(Yb1m z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yre z "level"=Yre s "level").
{ apply remaining_frame;[rewrite(Ybf(strlit "klen")Yrb eq_refl mid z None Choose I)|rewrite(Ybf(strlit "level")Yrb eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply YlEh;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YlEh;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YlEg _ _ _ _ Reset0);fold mid;rewrite(YlEg _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaR;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply YlEl;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybf(strlit "next_level")Y43 eq_refl z w None Parent I),(Ybf(strlit "next_slot")Y43 eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Yqr _ _ _ _ Rotate)as(a&A&Ra);destruct(Yqr _ _ _ _ Ra)as(b&B&C).
destruct(YcZ _ _ _ _ A)as(va&Va& ->);destruct(YcZ _ _ _ _ B)as(vb&Vb& ->);destruct(YcZ _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybf(strlit "result")Y6E eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yrb eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybf(strlit "result")Yrb eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y43 in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ym8 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybf(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdZM.
Module QdZN.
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
Import QaR Qap Qaz.
Import finite_map.
Import QN QT QJ Qap Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QbZ QaR Qaz Qap.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK2.
  Section Unroll.
Context {F:Type} (g:exp 64) (b:prog 64) (Inv:state 64 F->Prop) (last cheap:N).
Variable reserve:state 64 F->N.
Let loop:=While g b.
Let guard:=YE loop.
Hypothesis step:forall s res u,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Ykp res=true ->Inv u \/Yan g u=false.
Hypothesis price_last:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YE b(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Ykp res=true ->Inv u ->source_work YE b(dec_clock s)=Some k ->k+reserve u<=cheap+reserve s.
Theorem YlEq:forall s r t k,Inv s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YE loop s=Some k ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s.
Proof.
intro s;remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->r t k V E NT W.
assert(Stop:k<=guard+(guard+last) ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s).
{ intro B;exists 0%nat,(fun _=>s);split;[reflexivity|split;[split;[intros i _;auto|intros i Bad;lia]|change(N.of_nat 0)with 0;rewrite N.mul_0_l,N.add_0_r;lia]]. }
pose proof E as Whole;pose proof W as Total.
rewrite YaR in W;cbn[loop work_layer]in W;unfold Yan in W.
unfold loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[apply Stop;injection W as<-;unfold guard,loop;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[apply Stop;injection W as<-;unfold guard,loop;lia|].
destruct(clock s=?0)eqn:Z;[apply Stop;injection W as<-;unfold guard,loop;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE b(dec_clock s))as[j J].
pose proof(price_last s res u j V ltac:(lia)B nt J)as Cap.
rewrite<-YaR,J in W.
destruct(Ykp res)eqn:R;[|apply Stop;injection W as<-;unfold guard,loop;lia].
assert(tail:evaluate(loop,u)=(r,t))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaB YE loop u)as[a A];unfold loop in A;rewrite A in W;injection W as<-.
destruct(step s res u V ltac:(lia)B R)as[U|Off].
- pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less.
destruct(IH(clock u)ltac:(lia)u eq_refl r t a U tail NT A)as(m&f&Zero& (All&Next) &Cost).
pose proof(price_next s res u j V ltac:(lia)B R U J)as Small.
exists(S m),(fun i=>match i with O=>s|S i=>f i end);split;[reflexivity|split;[split|]].
+intros[|i]Hi;[auto|apply All;lia].
+intros[|i]Hi;[split;[lia|exists res;rewrite Zero;auto]|apply Next;lia].
+rewrite Nat2N.inj_succ;unfold guard,loop in*;nia.
- rewrite YaR in A;cbn[work_layer]in A;rewrite Off in A;injection A as<-.
apply Stop;unfold guard,loop;lia.
Qed.
End Unroll.
End QdZN.
Module QdZO.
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
Definition triple_limit:= (node_cells+6)/3+1.
Definition cells_plus:=List.map Ykah(List.seq 0(N.to_nat(node_cells+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
assert(In:forall j,j<node_cells+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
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
Definition four_limit:= (node_cells+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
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
End QdZO.
Module QdZP.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Lemma YlEr {A}(l r:list A):NoDup l ->NoDup r -> (forall x,In x l ->~In x r) ->NoDup(l++r).
Proof.
intros D E;induction D as[|a l F D IH];intro Apart;[exact E|].
constructor.
- rewrite in_app_iff;intros[Bad|Bad];[contradiction|exact(Apart a(or_introl eq_refl)Bad)].
- apply IH;intros x H;apply Apart;right;exact H.
Qed.
Lemma two_cells {A} (cells:list A) (x:nat->A) (child:A->A)a c:length cells<2*(c+1) -> (forall i,i<=c ->In(x(a+i))cells/\ In(child(x(a+i)))cells) -> (forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) -> (forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YlEr;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(I:incl(nodes++map child nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(Live i Hi)). }
pose proof(NoDup_incl_length E I)as L;unfold nodes in L;rewrite length_app,!length_map,length_seq in L;lia.
Qed.
End QdZP.
Module QdZQ.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdZP.
Lemma three_cells {A} (cells:list A) (x:nat->A) (mid child:A->A)a c:length cells<3*(c+1) -> (forall i,i<=c ->In(x(a+i))cells/\ In(mid(x(a+i)))cells/\ In(child(x(a+i)))cells) -> (forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) -> (forall i j,i<=c ->j<=c ->x(a+i)<>mid(x(a+j))) -> (forall y z,mid y=mid z ->y=z) -> (forall y,mid(mid y)=child y) -> (forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Gap Mono Twice Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YlEr;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(T:NoDup((nodes++map child nodes)++map mid nodes)).
{ apply YlEr;[exact E|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Mono u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ B)as(j&Hj& ->).
apply in_app_iff in G as[G|G].
- destruct(R _ G)as(i&Hi&Eq);exact(Gap i j Hi Hj(eq_sym Eq)).
- apply in_map_iff in G as(z&Eq&G);destruct(R _ G)as(i&Hi& ->).
rewrite<-Twice in Eq;apply Mono in Eq;exact(Gap j i Hj Hi(eq_sym Eq)). }
assert(I:incl((nodes++map child nodes)++map mid nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H];[apply in_app_iff in H as[H|H]|].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(proj2(Live i Hi))).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj1(proj2(Live i Hi))). }
pose proof(NoDup_incl_length T I)as L;unfold nodes in L;rewrite !length_app,!length_map,length_seq in L;lia.
Qed.
End QdZQ.
